-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm49_8_25_gap_closed_over_7658pct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:51:52.923223+00:00
-- url     : https://prove2.me/submissions/9fadfc7d-78ee-48ab-863d-8f4dadc0037a

import Mathlib

theorem solution :
    10000 * (3 * (320000 - 276394)) > 7658 * (1000000 - 3 * 276394) ∧
    (25 : Int) - 3 * 8 = 1 ∧ 3 * 25 = 75 := by
  norm_num
