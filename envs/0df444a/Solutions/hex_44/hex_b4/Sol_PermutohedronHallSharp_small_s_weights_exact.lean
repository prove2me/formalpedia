-- Prove2me | solution 1 for PermutohedronHallSharp.small_s_weights_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:30:33.688359+00:00
-- url     : https://prove2.me/submissions/0ed2a957-e166-4570-b05b-d27dc93452b3

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution :
    (116 = omegaA 2 ∧ 2 * 116 ≤ 2 * twoRhsA 1 1) ∧
    (123 + 123 = omegaA 3 ∧ 2 * 123 ≤ 3 * twoRhsA 1 2) ∧
    (124 + 144 + 124 = omegaA 4 ∧ 2 * 124 ≤ 4 * twoRhsA 1 3 ∧ 2 * 144 ≤ 6 * twoRhsA 2 2) ∧
    (145 + 140 + 140 + 145 = omegaA 5 ∧ 2 * 145 ≤ 5 * twoRhsA 1 4 ∧ 2 * 140 ≤ 10 * twoRhsA 2 3) ∧
    (240 + 120 + 30 + 120 + 240 = omegaA 6 ∧
      2 * 240 ≤ 6 * twoRhsA 1 5 ∧ 2 * 120 ≤ 15 * twoRhsA 2 4 ∧ 2 * 30 ≤ 20 * twoRhsA 3 3) := by
  decide
