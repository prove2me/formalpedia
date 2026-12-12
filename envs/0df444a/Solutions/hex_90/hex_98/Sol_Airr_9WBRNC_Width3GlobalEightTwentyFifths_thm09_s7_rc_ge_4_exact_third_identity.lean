-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm09_s7_rc_ge_4_exact_third_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:45:53.222648+00:00
-- url     : https://prove2.me/submissions/7ad4b162-ea2f-4294-8994-3ce501cabd89

import Mathlib
theorem solution (q : Int) (hq0 : 0 ≤ q) (hq1 : 3 * q ≤ 1) :
    0 ≤ q * (5 - 3 * q) := by
  have : q ≤ 0 ∨ 1 ≤ q := by omega
  have hq : q = 0 := by omega
  subst hq; norm_num
