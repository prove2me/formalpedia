-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O4_refutes_13_10
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:58:22.994421+00:00
-- url     : https://prove2.me/submissions/2c99d88a-f095-4519-9769-7ae4c1126352

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy

theorem solution :
    2 * 4999 * 5000 + 1 * 10000 = 10000 * 5000 ∧
    4 * 25023329 * (4 - 1) * (1 * 10000 + 4 * 4999) * (1 * 5000 + 4 * 1) =
      (25023329 + 12501667) * (
        4 * (1 * 10000 + 4 * 4999) * (1 * 5000 + 4 * 1)
        + 2 * 4999 * 4 * (4 - 1) * (1 * 5000 + 4 * 1)
        + 1 * 4 * (4 - 1) * (1 * 10000 + 4 * 4999)) ∧
    (8120576 : Nat) ^ 10 * 25023329 ^ 3 ≤ 12501667 ^ 3 * (10 ^ 7) ^ 10 ∧
    4999 ^ 13 * (10 ^ 7) ^ 10 ≤ 4060207 ^ 10 * 10000 ^ 13 ∧
    1 ^ 13 * (10 ^ 7) ^ 10 ≤ 156 ^ 10 * 5000 ^ 13 ∧
    2 * 4060207 + 156 < 8120576 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
