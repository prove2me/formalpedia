-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm60_c2c_unconditional_boost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:23:53.82004+00:00
-- url     : https://prove2.me/submissions/81c8a442-0f7c-4870-a7ef-f49641a7bc2c

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (rt c2c zA b2c_hi a2c_hi : Int)
    (hrt : 0 ≤ rt) (hc2c : zA - b2c_hi - a2c_hi ≤ c2c) :
    5 * rt * (zA - b2c_hi - a2c_hi) ≤ 5 * rt * c2c :=
  Int.mul_le_mul_of_nonneg_left hc2c (by omega)
