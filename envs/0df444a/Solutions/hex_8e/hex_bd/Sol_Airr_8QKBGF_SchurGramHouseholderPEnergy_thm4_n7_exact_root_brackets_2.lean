-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:02:28.867162+00:00
-- url     : https://prove2.me/submissions/d6a031fd-baff-4034-8187-e23cca593391

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution :
    (4 * 104378 ^ 3 + 7 * 104378 ^ 2 * 100000 : Nat) < 4 * 104378 * 100000 ^ 2 + 8 * 100000 ^ 3 ∧
    4 * 104379 * 100000 ^ 2 + 8 * 100000 ^ 3 < 4 * 104379 ^ 3 + 7 * 104379 ^ 2 * 100000 ∧
    306417 ^ 3 + 8 * 100000 ^ 3 < 12 * 306417 * 100000 ^ 2 ∧
    12 * 306418 * 100000 ^ 2 < 306418 ^ 3 + 8 * 100000 ^ 3 ∧
    223606 ^ 2 < 5 * 100000 ^ 2 ∧
    5 * 100000 ^ 2 < 223607 ^ 2 ∧
    8 * 90096 ^ 3 + 100000 ^ 3 < 4 * 90096 ^ 2 * 100000 + 4 * 90096 * 100000 ^ 2 ∧
    4 * 90097 ^ 2 * 100000 + 4 * 90097 * 100000 ^ 2 < 8 * 90097 ^ 3 + 100000 ^ 3 := by
  decide
