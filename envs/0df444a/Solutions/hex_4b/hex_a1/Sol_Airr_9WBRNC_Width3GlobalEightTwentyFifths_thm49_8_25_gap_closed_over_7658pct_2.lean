-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm49_8_25_gap_closed_over_7658pct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:21:01.135987+00:00
-- url     : https://prove2.me/submissions/e5f6dae3-e658-431e-b131-0092e78a1cb1

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    10000 * (3 * (320000 - 276394)) > 7658 * (1000000 - 3 * 276394) ∧
    (25 : Int) - 3 * 8 = 1 ∧ 3 * 25 = 75 := by
  omega
