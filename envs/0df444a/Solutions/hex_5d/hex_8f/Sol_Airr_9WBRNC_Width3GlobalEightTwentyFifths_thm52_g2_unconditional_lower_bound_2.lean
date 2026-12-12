-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm52_g2_unconditional_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:21:40.426864+00:00
-- url     : https://prove2.me/submissions/593ccec2-572a-4503-a755-eda944f8670b

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (z g2 G2 c t R : Int)
    (hg2 : G2 ≤ z * g2) (hc : 0 ≤ c) (ht : z * t + z * g2 ≤ R) :
    c * G2 ≤ c * (z * g2) ∧ z * t + G2 ≤ R := by
  constructor
  · exact Int.mul_le_mul_of_nonneg_left hg2 hc
  · omega
