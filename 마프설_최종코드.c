#define F_CPU 16000000UL
#include <avr/io.h>
#include <avr/interrupt.h>
#include <util/delay.h>
#include <util/atomic.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <util/twi.h>

// Hardware pins (JKIT-128-1)
#define SW1 PE4
#define SW2 PE5
#define TOUCH PE6
#define BUZZER PB4
#define TRIG PD5
#define ECHO PD4
#define LCD_SCL PD0
#define LCD_SDA PD1
#define LCD_ADDR_PRIMARY 0x27U
#define LCD_ADDR_SECONDARY 0x3FU
#define LCD_TWI_TIMEOUT 4UL
#define LCD_REFRESH_MS 40UL

// USB serial diagnostics (UART0, 57600 baud, 8N1).
#define DIST_DEBUG 1
#define DIST_LOG_INTERVAL_MS 1000UL
#define DIST_FND_INTERVAL_MS 1000UL
#define UART_BAUD 57600UL
#define UART_UBRR ((F_CPU + 4UL * UART_BAUD) / (8UL * UART_BAUD) - 1UL)

#define SUCCESS_MIN 9900UL
#define SUCCESS_MAX 10100UL
#define PERFECT_MIN 9990UL
#define PERFECT_MAX 10010UL
#define RESULT_DELAY 2000UL
#define MAX_TIME 99990UL
#define TIMEOUT 60000U
#define INVALID_DISTANCE 65535U
#define DIST_SAMPLE_MS 70UL
#define DIST_TIMEOUT_MS 60000UL
#define DIST_DETECT_MAX 500U // 50.0 cm, object detection only
#define DIST_BACKGROUND_GAP 30U
#define DIST_MOVE_THRESHOLD 15U
#define DIST_STILL_THRESHOLD 10U
#define DIST_STILL_TIME 700UL
#define DIST_DETECTED_DISPLAY_MS 500UL
#define DIST_DETECTED_BEEP_HZ 2200U
#define DIST_DETECTED_BEEP_MS 120U

// Mode 3 scoring (mm): target 100 mm = 10.0 cm.
#define DIST_PERFECT_MIN 95U
#define DIST_PERFECT_MAX 105U
#define DIST_SUCCESS_MIN 80U
#define DIST_SUCCESS_MAX 120U

enum
{
  RESULT_NONE,
  RESULT_PERFECT,
  RESULT_SUCCESS,
  RESULT_FAIL
};
enum
{
  GAME_IDLE,
  GAME_READY,
  GAME_RUNNING,
  GAME_RESULT
};
enum
{
  DIST_IDLE,
  DIST_BACKGROUND,
  DIST_WAIT_MOVE,
  DIST_MOVING
};

// Multiplayer is a UI/round layer; the original game engines remain unchanged.
#define MAX_PLAYERS 4U
#define MULTI_LAST_RESULT_MS 1500UL
enum
{
  MENU_PLAY_TYPE,
  MENU_PLAYER_COUNT,
  MENU_GAME
};
static uint8_t play_menu = MENU_PLAY_TYPE;
static uint8_t multiplayer_choice = 0; // 0 = single, 1 = multiplayer
static uint8_t player_count = 1;
static uint8_t current_player; // Zero-based index
static uint8_t round_active, round_summary, records_saved;
static uint16_t player_records[MAX_PLAYERS]; // centiseconds or mm; INVALID_DISTANCE = timeout
static uint32_t player_result_at;

static uint8_t mode = 0, game_state = GAME_IDLE;
static uint8_t game_result = RESULT_NONE, previous_touch = 0;
static uint32_t start_time, elapsed_time, result_time;
static uint8_t last_result = RESULT_NONE, result_revealed;
static uint16_t last_distance = INVALID_DISTANCE;
static uint16_t live_distance = INVALID_DISTANCE;
static uint32_t distance_fnd_at;
static uint8_t distance_fnd_started;
static volatile uint32_t system_millis, game_millis;

static uint8_t distance_state = DIST_IDLE;
static uint32_t distance_game_start, distance_last_sample, distance_still_start;
static uint32_t distance_detected_at;
static uint16_t background_distance, background_values[3], motion_ref;
static uint8_t background_count, background_invalid_count, lost_count, still_count;
static uint16_t still_min, still_max, recent_distances[3];

// Last physical ping, including idle previews, so pings remain spaced apart.
static uint32_t debug_last_ping;
static uint8_t debug_ping_started;
static uint16_t debug_previous_distance = INVALID_DISTANCE;
static uint32_t debug_last_log;
static uint8_t debug_log_started;
static uint16_t debug_raw_mm = INVALID_DISTANCE, debug_echo_ticks;
enum
{
  ECHO_OK,
  ECHO_ALREADY_HIGH,
  ECHO_NO_RISE,
  ECHO_NO_FALL,
  ECHO_OUT_OF_RANGE
};
static uint8_t debug_echo_status;

static const uint8_t fnd_number[10] = {
    0x3F, 0x06, 0x5B, 0x4F, 0x66, 0x6D, 0x7D, 0x07, 0x7F, 0x6F};
static const uint8_t fnd_select[4] = {0x08, 0x04, 0x02, 0x01};
static volatile uint8_t fnd_buffer[4] = {0, 0, 0, 0}; // Blank until a numeric measurement
static volatile uint8_t fnd_index;
static uint8_t buzzer_active;
static uint32_t buzzer_start_time;
static uint16_t buzzer_duration;

// Original result jingles: frequency (Hz), duration (ms).
// A zero frequency is a short silent gap between notes.
typedef struct
{
  uint16_t frequency, duration;
} BuzzerNote;
static const BuzzerNote perfect_jingle[] = {
    {1047, 100}, {0, 25}, {1319, 100}, {0, 25}, {1568, 110}, {0, 25}, {2093, 140}, {0, 45}, {1568, 100}, {0, 25}, {2093, 360}};
static const BuzzerNote pass_jingle[] = {
    {1047, 130}, {0, 45}, {1319, 240}};
static const BuzzerNote *buzzer_sequence;
static uint8_t buzzer_sequence_length, buzzer_sequence_index;

typedef struct
{
  uint8_t stable, candidate;
  uint32_t changed_at;
} Button;
static Button button1, button2;

// Timer2: display refresh and monotonic system clock (1 ms)
static void fnd_init(void)
{
  DDRC = 0xFF;
  DDRG |= 0x0F;
  PORTC = 0;
  PORTG &= ~0x0F;
}
static void timer2_init(void)
{
  TCCR2 = 0;
  TCNT2 = 0;
  OCR2 = 249;
  TIFR = (1 << OCF2);
  TIMSK |= (1 << OCIE2);
  TCCR2 = (1 << WGM21) | (1 << CS21) | (1 << CS20);
}
ISR(TIMER2_COMP_vect)
{
  system_millis++;
  PORTG &= ~0x0F;
  PORTC = fnd_buffer[fnd_index];
  PORTG |= fnd_select[fnd_index];
  fnd_index = (fnd_index + 1) & 3;
}
static uint32_t get_millis(void)
{
  uint32_t value;
  ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { value = system_millis; }
  return value;
}

// UART0 uses the board's built-in CP2102 (PE1/TXD0).
// Logging runs only outside input capture and only for mode 3.
static void uart_init(void)
{
#if DIST_DEBUG
  UCSR0B = 0;
  UCSR0A = (1 << U2X0);
  UBRR0H = (uint8_t)(UART_UBRR >> 8);
  UBRR0L = (uint8_t)UART_UBRR;
  UCSR0C = (1 << UCSZ01) | (1 << UCSZ00); // 8 data bits, no parity, 1 stop bit
  UCSR0B = (1 << TXEN0);
#endif
}
static void uart_log(const char *s)
{
#if DIST_DEBUG
  while (*s)
  {
    uint32_t t = get_millis();
    while (!(UCSR0A & (1 << UDRE0)))
    {
      if (get_millis() - t >= 4UL)
        return;
    }
    UDR0 = (uint8_t)*s++;
  }
#else
  (void)s;
#endif
}

// LCD1602 with a PCF8574 backpack: P0=RS, P1=RW, P2=E, P3=BL,
// P4..P7=D4..D7. 7-bit I2C address, hardware TWI on PD0/PD1.
static uint8_t lcd_address, lcd_online;
static uint8_t lcd_wanted[32], lcd_shown[32];
static uint8_t lcd_cursor = 0xFF, lcd_scan;
static uint32_t lcd_refresh_at;

static uint8_t twi_wait(void)
{
  uint32_t t = get_millis();
  while (!(TWCR & (1 << TWINT)))
  {
    if (get_millis() - t >= LCD_TWI_TIMEOUT)
      return 0;
  }
  return 1;
}
static uint8_t twi_stop(void)
{
  uint32_t t = get_millis();
  TWCR = (1 << TWINT) | (1 << TWEN) | (1 << TWSTO);
  while (TWCR & (1 << TWSTO))
  {
    if (get_millis() - t >= LCD_TWI_TIMEOUT)
    {
      TWCR = 0;
      return 0;
    }
  }
  return 1;
}
static void twi_init(void)
{
  // Do not change PD4/PD5 used by the ultrasonic sensor.
  DDRD &= ~((1 << LCD_SCL) | (1 << LCD_SDA));
  PORTD &= ~((1 << LCD_SCL) | (1 << LCD_SDA));
  // Board/backpack pull-ups; 16 MHz, prescaler 1, SCL 100 kHz.
  TWSR = 0;
  TWBR = 72;
  TWCR = (1 << TWEN);
}
static uint8_t twi_write(uint8_t address, const uint8_t *data, uint8_t n)
{
  uint8_t ok = 0;
  TWCR = (1 << TWINT) | (1 << TWSTA) | (1 << TWEN);
  if (!twi_wait() || (TW_STATUS != TW_START && TW_STATUS != TW_REP_START))
    goto done;
  TWDR = (uint8_t)(address << 1);
  TWCR = (1 << TWINT) | (1 << TWEN);
  if (!twi_wait() || TW_STATUS != TW_MT_SLA_ACK)
    goto done;
  for (uint8_t i = 0; i < n; i++)
  {
    TWDR = data[i];
    TWCR = (1 << TWINT) | (1 << TWEN);
    if (!twi_wait() || TW_STATUS != TW_MT_DATA_ACK)
      goto done;
  }
  ok = 1;
done:
  if (!twi_stop())
    ok = 0;
  return ok;
}
static uint8_t lcd_send(const uint8_t *data, uint8_t n)
{
  if (!lcd_online)
    return 0;
  if (!twi_write(lcd_address, data, n))
  {
    // A missing/disconnected LCD must not freeze the games.
    lcd_online = 0;
    return 0;
  }
  return 1;
}
static uint8_t lcd_nibble(uint8_t high)
{
  uint8_t b = (high & 0xF0) | 0x08;
  uint8_t bytes[3] = {b, (uint8_t)(b | 0x04), b};
  return lcd_send(bytes, 3);
}
static uint8_t lcd_byte(uint8_t value, uint8_t rs)
{
  uint8_t h = (value & 0xF0) | 0x08 | (rs ? 1 : 0);
  uint8_t l = (uint8_t)(value << 4) | 0x08 | (rs ? 1 : 0);
  uint8_t bytes[6] = {h, (uint8_t)(h | 4), h, l, (uint8_t)(l | 4), l};
  return lcd_send(bytes, 6);
}
static void lcd_init(void)
{
  twi_init();
  _delay_ms(50);
  // Try the two common PCF8574-family backpack addresses.
  if (twi_write(LCD_ADDR_PRIMARY, 0, 0))
    lcd_address = LCD_ADDR_PRIMARY;
  else
  {
    twi_init();
    if (twi_write(LCD_ADDR_SECONDARY, 0, 0))
      lcd_address = LCD_ADDR_SECONDARY;
    else
      return;
  }
  lcd_online = 1;
  uint8_t idle = 0x08;
  lcd_send(&idle, 1);
  lcd_nibble(0x30);
  _delay_ms(5);
  lcd_nibble(0x30);
  _delay_us(150);
  lcd_nibble(0x30);
  _delay_us(150);
  lcd_nibble(0x20);
  _delay_us(150);
  lcd_byte(0x28, 0); // 4-bit, 2 lines, 5x8 font
  lcd_byte(0x08, 0); // Display off during setup
  lcd_byte(0x01, 0);
  _delay_ms(2);
  lcd_byte(0x06, 0); // Increment cursor
  // Custom progress-bar characters 1..5: 1 to 5 filled columns.
  for (uint8_t level = 1; level <= 5; level++)
  {
    lcd_byte(0x40 | (level << 3), 0);
    uint8_t pixels = (uint8_t)((0x1FU << (5 - level)) & 0x1F);
    for (uint8_t row = 0; row < 8; row++)
      lcd_byte(pixels, 1);
  }
  lcd_byte(0x80, 0);
  lcd_byte(0x0C, 0); // Display on; cursor and blink off
  memset(lcd_shown, 0xFF, sizeof(lcd_shown));
  memset(lcd_wanted, ' ', sizeof(lcd_wanted));
  lcd_cursor = 0;
  lcd_scan = 0;
}
// Set an entire target row, padding leftover characters with spaces.
static void lcd_line(uint8_t row, const char *text)
{
  uint8_t *dest = lcd_wanted + row * 16;
  uint8_t i = 0;
  while (i < 16 && text[i])
  {
    dest[i] = (uint8_t)text[i];
    i++;
  }
  while (i < 16)
    dest[i++] = ' ';
}
static void lcd_bar(uint32_t value, uint32_t max)
{
  if (value > max)
    value = max;
  uint8_t pixels = (uint8_t)(value * 70UL / max);
  lcd_wanted[16] = '[';
  lcd_wanted[31] = ']';
  for (uint8_t i = 0; i < 14; i++)
  {
    uint8_t fill = pixels >= 5 ? 5 : pixels;
    lcd_wanted[17 + i] = fill ? fill : ' ';
    pixels -= fill;
  }
}
// Write at most one changed character per main-loop iteration.
// No clear-screen commands in the game loop, avoiding flicker and long delays.
static void lcd_flush_one(void)
{
  if (!lcd_online)
    return;
  for (uint8_t i = 0; i < 32; i++)
  {
    uint8_t idx = (lcd_scan + i) & 31;
    if (lcd_shown[idx] == lcd_wanted[idx])
      continue;
    if (lcd_cursor != idx)
    {
      uint8_t addr = idx < 16 ? idx : (0x40 + idx - 16);
      if (!lcd_byte(0x80 | addr, 0))
        return;
    }
    if (!lcd_byte(lcd_wanted[idx], 1))
      return;
    lcd_shown[idx] = lcd_wanted[idx];
    lcd_cursor = (idx == 15 || idx == 31) ? 0xFF : idx + 1;
    lcd_scan = (idx + 1) & 31;
    return;
  }
}

// Timer1: CTC for time games, input capture for distance game
static void timer1_time_init(void)
{
  ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
  {
    TIMSK &= ~(1 << OCIE1A);
    TCCR1A = 0;
    TCCR1B = 0;
    TCNT1 = 0;
    OCR1A = 249;
    game_millis = 0;
    TIFR = (1 << OCF1A) | (1 << ICF1) | (1 << TOV1);
    TIMSK |= (1 << OCIE1A);
    TCCR1B = (1 << WGM12) | (1 << CS11) | (1 << CS10);
  }
}
ISR(TIMER1_COMPA_vect) { game_millis++; }
static uint32_t get_game_millis(void)
{
  uint32_t value;
  ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { value = game_millis; }
  return value;
}
static void timer1_distance_init(void)
{
  ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
  {
    TIMSK &= ~(1 << OCIE1A);
    TCCR1A = 0;
    TCCR1B = 0;
    TCNT1 = 0;
    TIFR = (1 << OCF1A) | (1 << ICF1) | (1 << TOV1);
    TCCR1B = (1 << CS11) | (1 << ICES1);
  }
}

// Display helpers
static void fnd_set(uint8_t a, uint8_t b, uint8_t c, uint8_t d)
{
  ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
  {
    fnd_buffer[0] = a;
    fnd_buffer[1] = b;
    fnd_buffer[2] = c;
    fnd_buffer[3] = d;
  }
}
// FND is reserved for numeric records; all messages belong on the LCD.
static void fnd_blank(void) { fnd_set(0, 0, 0, 0); }
static void fnd_show_time(uint32_t time_ms)
{
  if (time_ms > MAX_TIME)
    time_ms = MAX_TIME;
  uint16_t v = time_ms / 10;
  fnd_set(v < 1000 ? 0 : fnd_number[v / 1000],
          fnd_number[(v / 100) % 10] | 0x80,
          fnd_number[(v / 10) % 10], fnd_number[v % 10]);
}
static void fnd_show_distance(uint16_t d)
{
  if (d == INVALID_DISTANCE || d > 9999)
  {
    fnd_blank();
    return;
  }
  fnd_set(d < 1000 ? 0 : fnd_number[d / 1000],
          d < 100 ? 0 : fnd_number[(d / 100) % 10],
          fnd_number[(d / 10) % 10] | 0x80, fnd_number[d % 10]);
}
// Timer0: hardware square wave on OC0/PB4
static void buzzer_init(void)
{
  DDRB |= (1 << BUZZER);
  PORTB &= ~(1 << BUZZER);
  TCCR0 = 0;
  TCNT0 = 0;
}
// Stop the hardware output, without cancelling a pending melody.
static void buzzer_output_off(void)
{
  TCCR0 = 0;
  PORTB &= ~(1 << BUZZER);
  buzzer_active = 0;
}
// Public stop also cancels the remaining notes of a melody.
static void buzzer_stop(void)
{
  buzzer_output_off();
  buzzer_sequence = 0;
  buzzer_sequence_length = 0;
  buzzer_sequence_index = 0;
}
static void buzzer_note(uint16_t frequency, uint16_t duration)
{
  buzzer_output_off();
  if (frequency)
  {
    uint32_t compare = F_CPU / (2UL * 64UL * frequency);
    if (compare > 256)
      compare = 256;
    if (compare < 1)
      compare = 1;
    OCR0 = (uint8_t)(compare - 1);
    TCNT0 = 0;
    TCCR0 = (1 << WGM01) | (1 << COM00) | (1 << CS02);
  }
  // Silent gaps also have a duration, so the sequence keeps advancing.
  buzzer_start_time = get_millis();
  buzzer_duration = duration;
  buzzer_active = 1;
}
static void buzzer_play(uint16_t frequency, uint16_t duration)
{
  buzzer_stop();
  if (frequency)
    buzzer_note(frequency, duration);
}
static void buzzer_play_sequence(const BuzzerNote *notes, uint8_t length)
{
  buzzer_stop();
  if (!length)
    return;
  buzzer_sequence = notes;
  buzzer_sequence_length = length;
  buzzer_sequence_index = 0;
  buzzer_note(notes[0].frequency, notes[0].duration);
}
static void buzzer_update(uint32_t now)
{
  if (!buzzer_active || now - buzzer_start_time < buzzer_duration)
    return;
  if (buzzer_sequence && ++buzzer_sequence_index < buzzer_sequence_length)
  {
    const BuzzerNote *note = &buzzer_sequence[buzzer_sequence_index];
    buzzer_note(note->frequency, note->duration);
  }
  else
  {
    buzzer_stop();
  }
}
static void buzzer_result_jingle(uint8_t result)
{
  if (result == RESULT_PERFECT)
  {
    buzzer_play_sequence(perfect_jingle,
                         sizeof(perfect_jingle) / sizeof(perfect_jingle[0]));
  }
  else if (result == RESULT_SUCCESS)
  {
    buzzer_play_sequence(pass_jingle,
                         sizeof(pass_jingle) / sizeof(pass_jingle[0]));
  }
}
static void buzzer_mode(void)
{
  if (mode == 1)
    buzzer_play(1000, 100);
  else if (mode == 2)
    buzzer_play(1250, 100);
  else
    buzzer_play(1500, 100);
}

// Input and 20-ms debounce
static void input_init(void)
{
  DDRE &= ~((1 << SW1) | (1 << SW2) | (1 << TOUCH));
  PORTE |= (1 << SW1) | (1 << SW2);
  PORTE &= ~(1 << TOUCH);
}
static uint8_t button_pressed(Button *btn, uint8_t pin)
{
  uint32_t now = get_millis();
  uint8_t pressed = !(PINE & (1 << pin));
  if (pressed != btn->candidate)
  {
    btn->candidate = pressed;
    btn->changed_at = now;
  }
  if (btn->stable != btn->candidate && now - btn->changed_at >= 20UL)
  {
    btn->stable = btn->candidate;
    return btn->stable;
  }
  return 0;
}
static uint8_t touch_read(void) { return !!(PINE & (1 << TOUCH)); }

// HC-SR04 input capture, distance in mm
static void ultrasonic_init(void)
{
  DDRD |= (1 << TRIG);
  DDRD &= ~(1 << ECHO);
  PORTD &= ~((1 << TRIG) | (1 << ECHO));
}
static uint8_t wait_capture(void)
{
  uint16_t start = TCNT1;
  while (!(TIFR & (1 << ICF1)))
  {
    if ((uint16_t)(TCNT1 - start) >= TIMEOUT)
      return 0;
  }
  return 1;
}
static uint16_t measure_distance(void)
{
  uint16_t rising, falling, ticks, distance;
  debug_last_ping = get_millis();
  debug_ping_started = 1;
  debug_raw_mm = INVALID_DISTANCE;
  debug_echo_ticks = 0;
  debug_echo_status = ECHO_OK;
  if (PIND & (1 << ECHO))
  {
    debug_echo_status = ECHO_ALREADY_HIGH;
    return INVALID_DISTANCE;
  }
  TCCR1B |= (1 << ICES1);
  TIFR = (1 << ICF1);
  PORTD &= ~(1 << TRIG);
  _delay_us(2);
  PORTD |= (1 << TRIG);
  _delay_us(10);
  PORTD &= ~(1 << TRIG);
  if (!wait_capture())
  {
    debug_echo_status = ECHO_NO_RISE;
    return INVALID_DISTANCE;
  }
  rising = ICR1;
  TCCR1B &= ~(1 << ICES1);
  TIFR = (1 << ICF1);
  if (!wait_capture())
  {
    debug_echo_status = ECHO_NO_FALL;
    return INVALID_DISTANCE;
  }
  falling = ICR1;
  ticks = (uint16_t)(falling - rising);
  distance = ((uint32_t)ticks * 10 + 58) / 116;
  debug_echo_ticks = ticks;
  debug_raw_mm = distance;
  if (distance < 20 || distance > 4000)
  {
    debug_echo_status = ECHO_OUT_OF_RANGE;
    return INVALID_DISTANCE;
  }
  return distance;
}
static uint16_t distance_diff(uint16_t a, uint16_t b) { return a > b ? a - b : b - a; }
static uint16_t median3(uint16_t a, uint16_t b, uint16_t c)
{
  uint16_t t;
  if (a > b)
  {
    t = a;
    a = b;
    b = t;
  }
  if (b > c)
  {
    t = b;
    b = c;
    c = t;
  }
  if (a > b)
  {
    t = a;
    a = b;
    b = t;
  }
  return b;
}

// Shared result handling for all three games.
// The numeric record is already on the display when this is called.
static void game_finish(uint8_t result)
{
  game_state = GAME_RESULT;
  game_result = result;
  last_result = result;
  result_revealed = 0;
  if (result == RESULT_PERFECT)
  {
    PORTA = 0xFF;
    buzzer_play(3500, 1000);
  }
  else if (result == RESULT_SUCCESS)
  {
    PORTA = (1 << PA1);
    buzzer_play(2500, 500);
  }
  else
  {
    PORTA = (1 << PA2);
    buzzer_play(500, 500);
  }
  result_time = get_millis();
}

static uint8_t distance_result(uint16_t d)
{
  if (d >= DIST_PERFECT_MIN && d <= DIST_PERFECT_MAX)
    return RESULT_PERFECT;
  if (d >= DIST_SUCCESS_MIN && d <= DIST_SUCCESS_MAX)
    return RESULT_SUCCESS;
  return RESULT_FAIL;
}

// Mode 3: calibration -> wait for movement -> track -> stop
static void distance_game_init(void)
{
  uint32_t now = get_millis();
  distance_state = DIST_BACKGROUND;
  distance_game_start = now;
  distance_last_sample = now - DIST_SAMPLE_MS;
  background_distance = INVALID_DISTANCE;
  background_count = 0;
  background_invalid_count = 0;
  motion_ref = INVALID_DISTANCE;
  lost_count = 0;
  still_count = 0;
  debug_previous_distance = INVALID_DISTANCE;
  uart_log("[MODE3] CALIBRATION START\r\n");
  distance_fnd_started = 0;
  fnd_blank();
}
static uint8_t distance_in_detect_range(uint16_t d)
{
  return d != INVALID_DISTANCE && d >= 20U && d <= DIST_DETECT_MAX;
}
static uint8_t is_foreground(uint16_t d)
{
  if (!distance_in_detect_range(d))
    return 0;
  if (background_distance == INVALID_DISTANCE)
    return 1;
  return (uint32_t)d + DIST_BACKGROUND_GAP <= background_distance;
}
static void reset_still(uint16_t d, uint32_t now)
{
  still_min = d;
  still_max = d;
  still_count = 1;
  distance_still_start = now;
  recent_distances[0] = d;
  recent_distances[1] = d;
  recent_distances[2] = d;
}
static void distance_wait_move(void)
{
  distance_state = DIST_WAIT_MOVE;
  game_state = GAME_READY;
  lost_count = 0;
  still_count = 0;
  motion_ref = INVALID_DISTANCE;
  PORTA = 0;
}
// Process a single captured distance using the original game rules.
static void mode3_process_sample(uint16_t d, uint32_t now)
{
  if (distance_state == DIST_BACKGROUND)
  {
    if (d == INVALID_DISTANCE)
    {
      background_count = 0;
      if (++background_invalid_count >= 3)
      {
        background_distance = INVALID_DISTANCE;
        distance_wait_move();
      }
    }
    else
    {
      background_invalid_count = 0;
      background_values[background_count++] = d;
      if (background_count >= 3)
      {
        uint16_t min = background_values[0], max = min;
        for (uint8_t i = 1; i < 3; i++)
        {
          if (background_values[i] < min)
            min = background_values[i];
          if (background_values[i] > max)
            max = background_values[i];
        }
        if (distance_diff(max, min) <= DIST_STILL_THRESHOLD)
        {
          background_distance = median3(background_values[0], background_values[1], background_values[2]);
          distance_wait_move();
        }
        else
          background_count = 0;
      }
    }
    return;
  }
  if (distance_state == DIST_WAIT_MOVE)
  {
    if (!is_foreground(d))
    {
      motion_ref = INVALID_DISTANCE;
      return;
    }
    if (motion_ref == INVALID_DISTANCE)
    {
      motion_ref = d;
      return;
    }
    if (distance_diff(d, motion_ref) < DIST_MOVE_THRESHOLD)
      return;
    distance_state = DIST_MOVING;
    game_state = GAME_RUNNING;
    lost_count = 0;
    reset_still(d, now);
    PORTA = (1 << PA0);
    // Announce confirmed movement only once per acquisition.
    distance_detected_at = now;
    buzzer_play(DIST_DETECTED_BEEP_HZ, DIST_DETECTED_BEEP_MS);
    return;
  }
  if (distance_state == DIST_MOVING)
  {
    if (!is_foreground(d))
    {
      still_count = 0;
      if (++lost_count >= 2)
        distance_wait_move();
      return;
    }
    lost_count = 0;
    if (!still_count)
    {
      reset_still(d, now);
      return;
    }
    if (d < still_min)
      still_min = d;
    if (d > still_max)
      still_max = d;
    if (distance_diff(still_max, still_min) > DIST_STILL_THRESHOLD)
    {
      reset_still(d, now);
      return;
    }
    if (still_count < 255)
      still_count++;
    recent_distances[0] = recent_distances[1];
    recent_distances[1] = recent_distances[2];
    recent_distances[2] = d;
    if (now - distance_still_start >= DIST_STILL_TIME && still_count >= 6)
    {
      uint16_t final_distance = median3(recent_distances[0], recent_distances[1], recent_distances[2]);
      last_distance = final_distance;
      fnd_show_distance(final_distance);
      distance_state = DIST_IDLE;
      game_finish(distance_result(final_distance));
    }
  }
}

#if DIST_DEBUG
static const char *debug_state_name(uint8_t state)
{
  switch (state)
  {
  case DIST_BACKGROUND:
    return "CALIB";
  case DIST_WAIT_MOVE:
    return "WAIT";
  case DIST_MOVING:
    return "MOVING";
  default:
    return "IDLE";
  }
}
static const char *debug_echo_name(void)
{
  switch (debug_echo_status)
  {
  case ECHO_ALREADY_HIGH:
    return "HIGH";
  case ECHO_NO_RISE:
    return "NO_RISE";
  case ECHO_NO_FALL:
    return "NO_FALL";
  case ECHO_OUT_OF_RANGE:
    return "RANGE";
  default:
    return "OK";
  }
}
static void debug_cm(char out[9], uint16_t mm)
{
  if (mm == INVALID_DISTANCE)
    strcpy(out, "--");
  else
    snprintf(out, 9, "%u.%u", (unsigned)(mm / 10), (unsigned)(mm % 10));
}
static void distance_debug_log(uint16_t d, uint8_t before, uint32_t now)
{
  // Keep DELTA relative to the previous physical sample, not the previous log.
  uint16_t previous = debug_previous_distance;
  debug_previous_distance = d;
  // Only throttle serial output. The sensor and game still run at 70 ms.
  if (debug_log_started && now - debug_last_log < DIST_LOG_INTERVAL_MS)
    return;
  debug_last_log = now;
  debug_log_started = 1;
  char raw[9], bg[9], delta[9], final[9], ref[9], line[192];
  uint8_t active = before != DIST_IDLE;
  debug_cm(raw, debug_raw_mm);
  debug_cm(bg, active ? background_distance : INVALID_DISTANCE);
  debug_cm(ref, active ? motion_ref : INVALID_DISTANCE);
  debug_cm(delta, d != INVALID_DISTANCE && previous != INVALID_DISTANCE
                      ? distance_diff(d, previous)
                      : INVALID_DISTANCE);
  debug_cm(final, game_state == GAME_RESULT ? last_distance : INVALID_DISTANCE);
  unsigned long stable = distance_state == DIST_MOVING && still_count
                             ? (unsigned long)(now - distance_still_start)
                             : 0;
  snprintf(line, sizeof(line),
           "[%lu] %s>%s DIST=%s BG=%s DELTA=%s REF=%s IN50=%u FG=%u STILL=%lu ECHO=%s TICKS=%u FINAL=%s\r\n",
           (unsigned long)now, active ? debug_state_name(before) : "PREVIEW",
           active ? debug_state_name(distance_state) : "PREVIEW",
           raw, bg, delta, ref, (unsigned)distance_in_detect_range(d),
           (unsigned)(active && is_foreground(d)), stable,
           debug_echo_name(), (unsigned)debug_echo_ticks, final);
  uart_log(line);
}
#endif

// Display a raw valid range in cm, independently of object detection and UART.
// A finalized score always takes precedence over live preview.
static void distance_fnd_update(uint16_t d, uint32_t now)
{
  if (mode != 3 || game_state == GAME_RESULT)
    return;
  if (distance_fnd_started && now - distance_fnd_at < DIST_FND_INTERVAL_MS)
    return;
  distance_fnd_started = 1;
  distance_fnd_at = now;
  fnd_show_distance(d); // Invalid echo blanks the FND instead of showing a false zero.
}

static uint8_t ping_due(uint32_t now)
{
  return !debug_ping_started || now - debug_last_ping >= DIST_SAMPLE_MS;
}
static void mode3_update(void)
{
  uint32_t now = get_millis();
  if (distance_state == DIST_IDLE)
  {
    // Preview before SW2. After a result, optional UART logs may continue,
    // but the FND keeps the final score (or stays blank on timeout).
    if ((game_state != GAME_RESULT || DIST_DEBUG) && ping_due(now))
    {
      uint16_t d = measure_distance();
      now = get_millis();
      distance_fnd_update(d, now);
#if DIST_DEBUG
      distance_debug_log(d, DIST_IDLE, now);
#endif
    }
    return;
  }
  if (now - distance_game_start >= DIST_TIMEOUT_MS)
  {
    distance_state = DIST_IDLE;
    game_state = GAME_RESULT;
    game_result = RESULT_NONE;
    last_result = RESULT_FAIL;
    result_revealed = 1;
    last_distance = INVALID_DISTANCE;
    fnd_blank();
    PORTA = (1 << PA2);
    buzzer_play(500, 500);
    uart_log("[MODE3] TIMEOUT - NO STABLE DISTANCE\r\n");
    return;
  }
  if (now - distance_last_sample < DIST_SAMPLE_MS || !ping_due(now))
    return;
  distance_last_sample = now;
  uint8_t before = distance_state;
  uint16_t d = measure_distance();
  now = get_millis();
  live_distance = d;
  mode3_process_sample(d, now);
  distance_fnd_update(d, now);
#if DIST_DEBUG
  distance_debug_log(d, before, now);
#else
  (void)before;
#endif
}

// Common preparation: first SW2 press never starts the time game
static void game_prepare(uint8_t current_touch)
{
  game_state = GAME_READY;
  game_result = RESULT_NONE;
  elapsed_time = 0;
  distance_state = DIST_IDLE;
  last_result = RESULT_NONE;
  result_revealed = 0;
  last_distance = live_distance = INVALID_DISTANCE;
  previous_touch = current_touch;
  PORTA = 0;
  buzzer_stop();
  if (mode == 3)
    distance_game_init();
  else
    fnd_blank();
}
static void change_mode(void)
{
  if (++mode > 3)
    mode = 1;
  distance_fnd_started = 0;
  debug_previous_distance = INVALID_DISTANCE;
  game_state = GAME_IDLE;
  game_result = RESULT_NONE;
  elapsed_time = 0;
  distance_state = DIST_IDLE;
  last_result = RESULT_NONE;
  result_revealed = 0;
  last_distance = live_distance = INVALID_DISTANCE;
  PORTA = 0;
  buzzer_stop();
  previous_touch = touch_read();
  if (mode == 3)
    timer1_distance_init();
  else
    timer1_time_init();
  fnd_blank();
  buzzer_mode();
  if (mode == 3)
    uart_log("[MODE3] UART0 OK - LIVE DISTANCE\r\n");
}

// Time game start/stop
static void game_start(uint32_t now)
{
  start_time = now;
  elapsed_time = 0;
  game_state = GAME_RUNNING;
  game_result = RESULT_NONE;
  PORTA = (1 << PA0);
  fnd_show_time(0);
  buzzer_play(2000, 100);
}
static void game_stop(uint32_t now)
{
  elapsed_time = now - start_time;
  if (elapsed_time > MAX_TIME)
    elapsed_time = MAX_TIME;
  fnd_show_time(elapsed_time);
  uint32_t display_time = (elapsed_time / 10) * 10;
  if (display_time >= PERFECT_MIN && display_time <= PERFECT_MAX)
  {
    game_finish(RESULT_PERFECT);
  }
  else if (display_time >= SUCCESS_MIN && display_time <= SUCCESS_MAX)
  {
    game_finish(RESULT_SUCCESS);
  }
  else
  {
    game_finish(RESULT_FAIL);
  }
}
static void result_update(uint32_t now)
{
  if (game_state == GAME_RESULT && game_result != RESULT_NONE && now - result_time >= RESULT_DELAY)
  {
    // Keep the numeric FND record; reveal the result on the LCD.
    // Start the celebration at the same result-reveal event.
    buzzer_result_jingle(game_result);
    result_revealed = 1;
    game_result = RESULT_NONE;
  }
}
static void mode1_update(uint32_t now, uint8_t touch)
{
  if (game_state == GAME_READY && !previous_touch && touch)
    game_start(now);
  else if (game_state == GAME_RUNNING && previous_touch && !touch)
    game_stop(now);
}
static void mode2_update(uint32_t now, uint8_t pressed)
{
  if (!pressed)
    return;
  if (game_state == GAME_READY)
    game_start(now);
  else if (game_state == GAME_RUNNING)
    game_stop(now);
}
static void time_update(uint32_t now)
{
  if (game_state != GAME_RUNNING)
    return;
  elapsed_time = now - start_time;
  if (elapsed_time >= MAX_TIME)
    game_stop(start_time + MAX_TIME);
  else
    fnd_show_time(elapsed_time);
}

// Multiplayer round management. Every player uses the same selected mode.
static void multiplayer_clear_round(void)
{
  round_active = 0;
  round_summary = 0;
  current_player = 0;
  records_saved = 0;
  player_result_at = 0;
  for (uint8_t i = 0; i < MAX_PLAYERS; i++)
    player_records[i] = INVALID_DISTANCE;
}

static void multiplayer_begin(uint8_t touch)
{
  multiplayer_clear_round();
  round_active = 1;
  game_prepare(touch);
}

static void multiplayer_return_menu(uint8_t touch)
{
  multiplayer_clear_round();
  play_menu = MENU_PLAY_TYPE;
  multiplayer_choice = 1;
  player_count = 1;
  mode = 0;
  game_state = GAME_IDLE;
  distance_state = DIST_IDLE;
  game_result = last_result = RESULT_NONE;
  result_revealed = 0;
  elapsed_time = 0;
  last_distance = live_distance = INVALID_DISTANCE;
  PORTA = 0;
  previous_touch = touch;
  buzzer_stop();
  fnd_blank();
  timer1_time_init();
}

// Record exactly once, after the original result has been revealed.
// Mode 3's timeout also sets result_revealed, so it counts as a completed turn.
static void multiplayer_record_update(uint32_t now)
{
  if (!round_active || game_state != GAME_RESULT || !result_revealed)
    return;
  if (records_saved == current_player)
  {
    player_records[current_player] = mode == 3
                                         ? last_distance
                                         : (uint16_t)(elapsed_time / 10UL);
    records_saved++;
    player_result_at = now;
  }
  if (records_saved == player_count &&
      now - player_result_at >= MULTI_LAST_RESULT_MS)
  {
    round_summary = 1;
  }
}

// Returns 1 only if the menu / between-turn layer owns this loop.
// The same switch event must never also enter the original game engine.
static uint8_t multiplayer_input(uint8_t sw1, uint8_t sw2, uint8_t touch)
{
  if (play_menu == MENU_PLAY_TYPE)
  {
    if (sw1 && !sw2)
    {
      multiplayer_choice ^= 1;
      buzzer_play(1000, 80);
    }
    else if (sw2 && !sw1)
    {
      if (multiplayer_choice)
      {
        player_count = MAX_PLAYERS;
        play_menu = MENU_PLAYER_COUNT;
      }
      else
      {
        player_count = 1;
        play_menu = MENU_GAME;
      }
      buzzer_play(1500, 80);
    }
    return 1;
  }
  if (play_menu == MENU_PLAYER_COUNT)
  {
    if (sw1 && !sw2)
    {
      player_count = player_count >= MAX_PLAYERS ? 2 : player_count + 1;
      buzzer_play(1000, 80);
    }
    else if (sw2 && !sw1)
    {
      play_menu = MENU_GAME;
      buzzer_play(1500, 80);
    }
    return 1;
  }

  if (round_summary)
  {
    // Summary is held on screen until the user chooses an action.
    if (sw1 && !sw2)
      multiplayer_return_menu(touch);
    else if (sw2 && !sw1)
      multiplayer_begin(touch);
    return 1;
  }

  if (round_active && game_state == GAME_RESULT)
  {
    // Do not skip the original two-second record/reveal animation.
    // The next SW2 press prepares the next player, not the previous one.
    if (sw2 && !sw1 && result_revealed &&
        records_saved == current_player + 1 &&
        records_saved < player_count)
    {
      current_player++;
      game_prepare(touch);
    }
    return 1;
  }

  if (!round_active && player_count > 1 && mode != 0 &&
      game_state == GAME_IDLE && sw2 && !sw1)
  {
    multiplayer_begin(touch);
    return 1;
  }
  return 0;
}

static const char *multiplayer_result_name(void)
{
  if (last_result == RESULT_PERFECT)
    return "PERFECT!";
  if (last_result == RESULT_SUCCESS)
    return "PASS!";
  return "FAIL!";
}

// Numeric record for one player in the summary. Two records plus a unit
// label fit within one 16-character row. FAIL due to timeout is shown as ----.
static void multiplayer_field(uint8_t player, char out[8])
{
  uint16_t record = player_records[player];
  out[0] = (char)('1' + player);
  out[1] = ':';

  if (mode == 3)
  {
    if (record == INVALID_DISTANCE || record > DIST_DETECT_MAX)
    {
      memcpy(out + 2, "----", 5);
      return;
    }
    uint16_t cm = record / 10U;
    out[2] = cm >= 10 ? (char)('0' + cm / 10U) : ' ';
    out[3] = (char)('0' + cm % 10U);
    out[4] = '.';
    out[5] = (char)('0' + record % 10U);
    out[6] = 0;
  }
  else
  {
    if (record > MAX_TIME / 10UL)
    {
      memcpy(out + 2, "-----", 6);
      return;
    }
    uint16_t seconds = record / 100U;
    out[2] = seconds >= 10 ? (char)('0' + seconds / 10U) : ' ';
    out[3] = (char)('0' + seconds % 10U);
    out[4] = '.';
    out[5] = (char)('0' + (record / 10U) % 10U);
    out[6] = (char)('0' + record % 10U);
    out[7] = 0;
  }
}

static void multiplayer_summary_row(uint8_t row, uint8_t first)
{
  char a[8], b[8], line[17];
  if (first >= player_count)
  {
    lcd_line(row, "SW1:MENU SW2:NEW");
    return;
  }
  multiplayer_field(first, a);
  if (first + 1 >= player_count)
  {
    snprintf(line, sizeof(line), "%s%s", a, mode == 3 ? "cm" : "s");
  }
  else
  {
    multiplayer_field(first + 1, b);
    if (mode == 3)
      snprintf(line, sizeof(line), "%.6s %.6scm", a, b);
    else
      snprintf(line, sizeof(line), "%.7s %.7ss", a, b);
  }
  lcd_line(row, line);
}

// English LCD screen for every game state; the FND retains numeric records only.
static void lcd_render_game(uint32_t now)
{
  char line[17];
  if (mode == 0)
  {
    lcd_line(0, "   TIMING GAME");
    lcd_line(1, "SW1: SELECT MODE");
  }
  else if (game_state == GAME_IDLE)
  {
    lcd_line(0, mode == 1 ? "MODE 1: TOUCH" : mode == 2 ? "MODE 2: BUTTON"
                                                        : "MODE 3: DISTANCE");
    lcd_line(1, "SW2: READY");
  }
  else if (game_state == GAME_READY)
  {
    if (mode == 1)
    {
      lcd_line(0, "PLAY - 10 SEC");
      lcd_line(1, "TOUCH TO START");
    }
    else if (mode == 2)
    {
      lcd_line(0, "PLAY - 10 SEC");
      lcd_line(1, "SW2: START");
    }
    else if (distance_state == DIST_BACKGROUND)
    {
      lcd_line(0, "CALIBRATING...");
      lcd_line(1, "CLEAR THE TRACK");
    }
    else if (distance_state == DIST_WAIT_MOVE && motion_ref != INVALID_DISTANCE)
    {
      lcd_line(0, "OBJECT IN RANGE");
      lcd_line(1, "WAITING FOR MOVE");
    }
    else
    {
      lcd_line(0, "PLAY - 10.0 cm");
      lcd_line(1, "THROW THE OBJECT");
    }
  }
  else if (game_state == GAME_RUNNING)
  {
    if (mode == 3)
    {
      if (live_distance == INVALID_DISTANCE || !is_foreground(live_distance))
      {
        lcd_line(0, "SEARCHING...");
      }
      else if (now - distance_detected_at < DIST_DETECTED_DISPLAY_MS)
      {
        lcd_line(0, "OBJECT DETECTED");
      }
      else
      {
        snprintf(line, sizeof(line), "TRACK: %u.%u cm",
                 (unsigned)(live_distance / 10), (unsigned)(live_distance % 10));
        lcd_line(0, line);
      }
      // Progress is the continuous stable-distance window, not travel distance.
      lcd_bar(still_count ? now - distance_still_start : 0, DIST_STILL_TIME);
    }
    else
    {
      uint32_t ms = elapsed_time > MAX_TIME ? MAX_TIME : elapsed_time;
      snprintf(line, sizeof(line), "TIME: %lu.%02lu s",
               (unsigned long)(ms / 1000), (unsigned long)((ms / 10) % 100));
      lcd_line(0, line);
      lcd_bar(ms, 10000UL);
    }
  }
  else if (game_state == GAME_RESULT)
  {
    if (!result_revealed)
      lcd_line(0, "  FINAL RECORD");
    else if (last_result == RESULT_PERFECT)
      lcd_line(0, "DONE! PERFECT!!!");
    else if (last_result == RESULT_SUCCESS)
      lcd_line(0, "      PASS!");
    else
      lcd_line(0, "      FAIL!");
    if (mode == 3)
    {
      if (last_distance == INVALID_DISTANCE)
        lcd_line(1, "NO STABLE DIST");
      else
      {
        snprintf(line, sizeof(line), "DIST: %u.%u cm",
                 (unsigned)(last_distance / 10), (unsigned)(last_distance % 10));
        lcd_line(1, line);
      }
    }
    else
    {
      uint32_t ms = elapsed_time > MAX_TIME ? MAX_TIME : elapsed_time;
      snprintf(line, sizeof(line), "TIME: %lu.%02lu s",
               (unsigned long)(ms / 1000), (unsigned long)((ms / 10) % 100));
      lcd_line(1, line);
    }
  }
}
// Keep the original single-player LCD screens, with compact player labels
// during a multiplayer turn and an all-player records screen at the end.
static void lcd_render(uint32_t now)
{
  char line[17];
  char player = (char)('1' + current_player);

  if (play_menu == MENU_PLAY_TYPE)
  {
    lcd_line(0, multiplayer_choice ? "> MULTIPLAYER" : "> SINGLE PLAYER");
    lcd_line(1, "SW1:SEL SW2:OK");
    return;
  }
  if (play_menu == MENU_PLAYER_COUNT)
  {
    snprintf(line, sizeof(line), "PLAYERS: %u", (unsigned int)player_count);
    lcd_line(0, line);
    lcd_line(1, "SW1:SEL SW2:OK");
    return;
  }
  if (round_summary)
  {
    multiplayer_summary_row(0, 0);
    multiplayer_summary_row(1, 2);
    return;
  }

  // Preserve the original instructions, progress bars, and single-player UI.
  lcd_render_game(now);
  if (player_count == 1)
    return;

  if (!round_active)
  {
    if (mode == 0)
    {
      snprintf(line, sizeof(line), "MULTIPLAYER %uP", (unsigned int)player_count);
      lcd_line(0, line);
    }
    else if (game_state == GAME_IDLE)
    {
      snprintf(line, sizeof(line), "%uP SW2:READY", (unsigned int)player_count);
      lcd_line(1, line);
    }
    return;
  }

  if (game_state == GAME_READY)
  {
    if (mode != 3)
    {
      snprintf(line, sizeof(line), "P%c PLAY - 10 SEC", player);
    }
    else if (distance_state == DIST_BACKGROUND)
    {
      snprintf(line, sizeof(line), "P%c CALIBRATING", player);
    }
    else if (distance_state == DIST_WAIT_MOVE && motion_ref != INVALID_DISTANCE)
    {
      snprintf(line, sizeof(line), "P%c IN RANGE", player);
    }
    else
    {
      snprintf(line, sizeof(line), "P%c GO - 10.0cm", player);
    }
    lcd_line(0, line);
  }
  else if (game_state == GAME_RUNNING)
  {
    if (mode != 3)
    {
      uint32_t ms = elapsed_time > MAX_TIME ? MAX_TIME : elapsed_time;
      snprintf(line, sizeof(line), "P%c %lu.%02lu s", player,
               (unsigned long)(ms / 1000UL),
               (unsigned long)((ms / 10UL) % 100UL));
    }
    else if (live_distance == INVALID_DISTANCE || !is_foreground(live_distance))
    {
      snprintf(line, sizeof(line), "P%c SEARCHING", player);
    }
    else if (now - distance_detected_at < DIST_DETECTED_DISPLAY_MS)
    {
      snprintf(line, sizeof(line), "P%c OBJ DETECTED", player);
    }
    else
    {
      snprintf(line, sizeof(line), "P%c TRACK:%u.%ucm", player,
               (unsigned int)((live_distance / 10U) % 100U),
               (unsigned int)(live_distance % 10));
    }
    lcd_line(0, line); // The original game progress bar stays on row 2.
  }
  else if (game_state == GAME_RESULT)
  {
    if (!result_revealed)
    {
      snprintf(line, sizeof(line), "P%c FINAL RECORD", player);
      lcd_line(0, line);
      return; // The original numeric record remains on row 2.
    }
    snprintf(line, sizeof(line), "P%c %s", player, multiplayer_result_name());
    lcd_line(0, line);
    if (current_player + 1 < player_count)
    {
      // Record + next-player instruction, always within 16 LCD characters.
      if (mode == 3 && last_distance == INVALID_DISTANCE)
      {
        lcd_line(1, "TIMEOUT SW2:NEXT");
      }
      else if (mode == 3)
      {
        snprintf(line, sizeof(line), "%u.%ucm SW2:NEXT",
                 (unsigned int)((last_distance / 10U) % 100U),
                 (unsigned int)(last_distance % 10));
        lcd_line(1, line);
      }
      else
      {
        snprintf(line, sizeof(line), "%lu.%02lus SW2:NEXT",
                 (unsigned long)((elapsed_time / 1000UL) % 100UL),
                 (unsigned long)((elapsed_time / 10UL) % 100UL));
        lcd_line(1, line);
      }
    }
  }
}

static void lcd_service(void)
{
  if (!lcd_online)
    return;
  uint32_t now = get_millis();
  if (now - lcd_refresh_at >= LCD_REFRESH_MS)
  {
    lcd_refresh_at = now;
    lcd_render(now);
  }
  lcd_flush_one();
}

int main(void)
{
  DDRA = 0xFF;
  PORTA = 0;
  fnd_init();
  input_init();
  buzzer_init();
  ultrasonic_init();
  timer1_time_init();
  timer2_init();
  sei();
  uart_init();
  uart_log("[BOOT] UART0 DISTANCE DEBUG - 57600 8N1\r\n");
  lcd_init();
  previous_touch = touch_read();
  fnd_blank();
  lcd_render(get_millis());
  while (1)
  {
    buzzer_update(get_millis());
    uint8_t sw1 = button_pressed(&button1, SW1);
    uint8_t sw2 = button_pressed(&button2, SW2);
    uint8_t touch = touch_read();

    if (multiplayer_input(sw1, sw2, touch))
    {
      uint32_t now = get_millis();
      result_update(now);
      multiplayer_record_update(now);
      previous_touch = touch;
      lcd_service();
      _delay_ms(1);
      continue;
    }

    // Keep one mode locked until all multiplayer turns have finished.
    // Single-player retains its original mode-switch behavior.
    if (sw1 && !round_active && (game_state != GAME_RUNNING || mode == 3))
    {
      change_mode();
      lcd_render(get_millis());
      lcd_service();
      _delay_ms(1);
      continue;
    }

    // Startup screen: only SW1 selects the first mode.
    if (mode == 0)
    {
      previous_touch = touch;
      lcd_service();
      _delay_ms(1);
      continue;
    }

    // First SW2 press only arms the game; never reuse it for mode 2 start.
    // In mode 3, SW2 also allows recalibration/restart during tracking.
    if (sw2 && (game_state == GAME_IDLE || game_state == GAME_RESULT || mode == 3))
    {
      game_prepare(touch);
      lcd_render(get_millis());
      lcd_service();
      _delay_ms(1);
      continue;
    }

    if (mode == 3)
    {
      mode3_update();
    }
    else
    {
      uint32_t now = get_game_millis();
      if (mode == 1)
        mode1_update(now, touch);
      else
        mode2_update(now, sw2);
      time_update(get_game_millis());
    }
    // Apply the same two-second record display to all three games.
    result_update(get_millis());
    multiplayer_record_update(get_millis());
    previous_touch = touch;
    lcd_service();
    _delay_ms(1);
  }
  return 0;
}
