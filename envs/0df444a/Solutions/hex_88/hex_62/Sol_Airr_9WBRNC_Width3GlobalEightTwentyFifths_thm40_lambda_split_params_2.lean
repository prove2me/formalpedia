-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm40_lambda_split_params
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:49:07.997416+00:00
-- url     : https://prove2.me/submissions/b6ed05f3-114a-4bc8-9456-52a7df776af1

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    (21 : Int) + 29 = 50 ∧ 0 < (21 : Int) ∧ 0 < (29 : Int) := by decide
