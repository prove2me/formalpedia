-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:02:00.322861+00:00
-- url     : https://prove2.me/submissions/57e49a98-177b-4075-9fae-9c68df912671

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution :
    53 ^ 2 < 22 ^ 2 * 6 ∧
    32 ^ 2 < 5 ^ 2 * 42 ∧
    81 < 53 + 32 ∧
    44 ^ 2 * 3 < 77 ^ 2 ∧
    9 ^ 2 * 21 < 42 ^ 2 ∧
    77 + 42 < 229 ∧
    229 ^ 2 < 162 ^ 2 * 2 ∧
    1 * 42 + 252 * 9 = 616 * 3 + 22 * 21 ∧
    1 + 252 + 616 + 22 = 891 ∧
    1 * 42 ^ 2 + 252 * 9 ^ 2 + 616 * 3 ^ 2 + 22 * 21 ^ 2 = 891 * 42 := by
  decide
