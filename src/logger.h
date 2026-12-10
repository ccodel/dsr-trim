/**
 * @file logger.h
 * @brief A logging tool with levels of verbosity.
 * 
 * @author Cayden Codel (ccodel@andrew.cmu.edu)
 * @date 2025-01-08
 */

#ifndef _LOGGER_H_
#define _LOGGER_H_

// Lets the compiler check `printf`-style format strings against their args.
#if defined(__GNUC__) || defined(__clang__)
#define PRINTF_LIKE(fmt_idx, args_idx) \
  __attribute__((format(printf, fmt_idx, args_idx)))
#else
#define PRINTF_LIKE(fmt_idx, args_idx)
#endif

#define FATAL_ERR_IF(cond, ...) do { \
  if (cond) { \
    log_fatal_err(__VA_ARGS__); \
  } \
} while (0)

/**
 * @brief The verbosity levels.
 * 
 * The corresponding message is printed if the global verbosity level
 * is at least as verbose as the level. For example, `VL_QUIET` messages
 * are always printed, while `VL_VERBOSE` messages are only printed when
 * the verbosity level is set to `VL_VERBOSE`.
 */
typedef enum verbosity_level {
  VL_QUIET = 0,
  VL_NORMAL = 1,
  VL_VERBOSE = 2
} vlevel_t;

// The global verbosity level. By default, it is set to `VL_NORMAL`.
extern vlevel_t verbosity_level;

// The verbosity level for error messages. By default, it is set to `VL_QUIET`.
extern vlevel_t err_verbosity_level;

// Logs a message to `stdout` if the provided `level` is `<= verbosity_level`.
// Does not begin with a `"c "` or end with a newline `'\n'`.
void log_raw(vlevel_t level, const char *format, ...) PRINTF_LIKE(2, 3);

// Logs a message to `stdout` if the provided `level` is `<= verbosity_level`.
// Begins the message with `"c "` and ends it with a newline `'\n'`.
void log_msg(vlevel_t level, const char *format, ...) PRINTF_LIKE(2, 3);

void logc(const char *format, ...) PRINTF_LIKE(1, 2);     // Alias for `log_msg(VL_NORMAL, ...)`.
void logc_raw(const char *format, ...) PRINTF_LIKE(1, 2); // Alias for `log_raw(VL_NORMAL, ...)`.
void logv(const char *format, ...) PRINTF_LIKE(1, 2);     // Alias for `log_msg(VL_VERBOSE, ...)`.
void logv_raw(const char *format, ...) PRINTF_LIKE(1, 2); // Alias for `log_raw(VL_VERBOSE, ...)`.

// Logs a message to `stderr`.
// Begins the message with `"Error: "` and end the message with a newline `'\n'`.
void log_err(const char *format, ...) PRINTF_LIKE(1, 2);

// Logs a message to `stderr`.
// Does not begin with a `"c "` or end with a newline `'\n'`.
void log_err_raw(const char *format, ...) PRINTF_LIKE(1, 2);

// Logs a fatal error (along with a newline `'\n'`) and exits.
void log_fatal_err(const char *format, ...) PRINTF_LIKE(1, 2);

#endif /* _LOGGER_H_ */