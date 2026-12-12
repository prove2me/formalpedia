-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm09_s7_rc_ge_4_exact_third_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:48:18.569855+00:00
-- url     : https://prove2.me/submissions/cb94307e-26d2-449b-854f-8b2ce2f9a4bb

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (q : Int) (hq0 : 0 ≤ q) (hq1 : 3 * q ≤ 1) :
    0 ≤ q * (5 - 3 * q) := by
  have h5 : 0 ≤ 5 - 3 * q := by omega
  exact Int.mul_nonneg hq0 h5
