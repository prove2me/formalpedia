-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm60_c2c_unconditional_boost
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:22.237507+00:00
-- url     : https://prove2.me/submissions/e2faa417-706f-469b-8848-0d4c70316217

import Mathlib

theorem solution (rt c2c zA b2c_hi a2c_hi : Int)
    (hrt : 0 ≤ rt) (hc2c : zA - b2c_hi - a2c_hi ≤ c2c) :
    5 * rt * (zA - b2c_hi - a2c_hi) ≤ 5 * rt * c2c := by
  have := mul_le_mul_of_nonneg_left hc2c (by omega : (0:Int) ≤ 5 * rt)
  exact this
