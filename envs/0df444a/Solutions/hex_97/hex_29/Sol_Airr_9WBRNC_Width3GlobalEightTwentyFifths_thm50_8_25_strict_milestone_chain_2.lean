-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm50_8_25_strict_milestone_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:21:12.432531+00:00
-- url     : https://prove2.me/submissions/a2a6f2e6-ebdd-4efa-9d97-d64f23443566

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    3 * 1000000 < 11 * 276393 ∧
    276394 * 100000 < 29816 * 1000000 ∧
    29816 * 50000 < 15221 * 100000 ∧
    15221 * 100 < 31 * 50000 ∧
    31 * 19 < 6 * 100 ∧
    6 * 25 < 8 * 19 ∧
    8 * 3 < 25 := by
  omega
