-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:03:41.456828+00:00
-- url     : https://prove2.me/submissions/a656b276-0fe8-4a9c-be0e-ce35ada22d9c

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution :
    4 * 999 * 1000 + 1 * 4000 = 4000 * 1000 ∧
    4 * 5013989 * (8 - 3) * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1) =
      (5013989 + 1250171) * (
        8 * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1)
        + 4 * 999 * 8 * (8 - 3) * (3 * 1000 + 8 * 1)
        + 1 * 8 * (8 - 3) * (3 * 4000 + 8 * 999)) ∧
    (465835 : Nat) ^ 20 * 5013989 ^ 11 ≤ 1250171 ^ 11 * (10 ^ 6) ^ 20 ∧
    999 ^ 31 * (10 ^ 6) ^ 20 ≤ 116449 ^ 20 * 4000 ^ 31 ∧
    1 ^ 31 * (10 ^ 6) ^ 20 ≤ 23 ^ 20 * 1000 ^ 31 ∧
    4 * 116449 + 23 < 465835 := by
  decide
