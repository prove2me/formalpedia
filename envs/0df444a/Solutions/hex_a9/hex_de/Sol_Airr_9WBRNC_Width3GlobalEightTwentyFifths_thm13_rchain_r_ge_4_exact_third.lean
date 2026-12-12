-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm13_rchain_r_ge_4_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:45:54.926095+00:00
-- url     : https://prove2.me/submissions/2588b25c-268f-4423-b187-59c755054e63

import Mathlib
theorem solution (r : Int) (hr : 4 ≤ r) :
    4 * (2 * r + 1) ≤ 9 * r := by omega
