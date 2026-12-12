-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:05:39.435302+00:00
-- url     : https://prove2.me/submissions/de7558e1-bace-40fe-86f4-9d752172f29a

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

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
