-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm13_rchain_r_ge_4_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:48:34.968627+00:00
-- url     : https://prove2.me/submissions/0a4d598b-b30a-43c6-b809-00e8ae106b62

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (r : Int) (hr : 4 ≤ r) :
    4 * (2 * r + 1) ≤ 9 * r := by omega
