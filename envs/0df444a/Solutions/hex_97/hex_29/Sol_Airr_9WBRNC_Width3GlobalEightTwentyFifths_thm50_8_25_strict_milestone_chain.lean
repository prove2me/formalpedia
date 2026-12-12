-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm50_8_25_strict_milestone_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:03:15.710934+00:00
-- url     : https://prove2.me/submissions/6048bd0e-4d98-440a-8a17-a6e53bc06103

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
  first
    | decide
    | (intros; omega)
    | grind
    | (refine ⟨?_, ?_⟩ <;> grind)
