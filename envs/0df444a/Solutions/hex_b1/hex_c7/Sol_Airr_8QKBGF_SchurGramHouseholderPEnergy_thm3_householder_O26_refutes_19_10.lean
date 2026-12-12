-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O26_refutes_19_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:01:15.677285+00:00
-- url     : https://prove2.me/submissions/fb2e24cc-31fb-4b21-9b9c-6b18f51c53e1

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution :
    24 * 3333 * 10000 + 1 * 80000 = 80000 * 10000 ∧
    4 * 24648008283 * (48 - 23) * (23 * 80000 + 48 * 3333) * (23 * 10000 + 48 * 1) =
      (24648008283 + 1026786317) * (
        48 * (23 * 80000 + 48 * 3333) * (23 * 10000 + 48 * 1)
        + 24 * 3333 * 48 * (48 - 23) * (23 * 10000 + 48 * 1)
        + 1 * 48 * (48 - 23) * (23 * 80000 + 48 * 3333)) ∧
    (57243794 : Nat) ^ 10 * 24648008283 ^ 9 ≤ 1026786317 ^ 9 * (10 ^ 9) ^ 10 ∧
    3333 ^ 19 * (10 ^ 9) ^ 10 ≤ 2385153 ^ 10 * 80000 ^ 19 ∧
    1 ^ 19 * (10 ^ 9) ^ 10 ≤ 26 ^ 10 * 10000 ^ 19 ∧
    24 * 2385153 + 26 < 57243794 := by
  decide
