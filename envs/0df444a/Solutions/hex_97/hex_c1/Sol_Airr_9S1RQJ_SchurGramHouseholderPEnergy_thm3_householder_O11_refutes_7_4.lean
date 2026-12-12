-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:04:14.897613+00:00
-- url     : https://prove2.me/submissions/989228c8-2b1a-41f2-977f-c1881478f583

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution :
    9 * 1999 * 2000 + 1 * 18000 = 18000 * 2000 ∧
    4 * 160181941 * (9 - 4) * (4 * 18000 + 9 * 1999) * (4 * 2000 + 9 * 1) =
      (160181941 + 17778039) * (
        9 * (4 * 18000 + 9 * 1999) * (4 * 2000 + 9 * 1)
        + 9 * 1999 * 9 * (9 - 4) * (4 * 2000 + 9 * 1)
        + 1 * 9 * (9 - 4) * (4 * 18000 + 9 * 1999)) ∧
    (1922882 : Nat) ^ 4 * 160181941 ^ 3 ≤ 17778039 ^ 3 * (10 ^ 7) ^ 4 ∧
    1999 ^ 7 * (10 ^ 7) ^ 4 ≤ 213647 ^ 4 * 18000 ^ 7 ∧
    1 ^ 7 * (10 ^ 7) ^ 4 ≤ 17 ^ 4 * 2000 ^ 7 ∧
    9 * 213647 + 17 < 1922882 := by
  decide
