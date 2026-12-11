-- Prove2me | solution 1 for QuantumEpigenetics.T36_semiconservative_mitotic_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:02:58.026427+00:00
-- url     : https://prove2.me/submissions/ce683299-5070-43f3-a4b7-e2710610c4d4

import Mathlib.Tactic

theorem solution : (2 * 3 - 1 = 5 ∧ 3 + 1 = 4) ∧
    (2 * 4 - 1 = 7 ∧ 4 + 1 = 5) ∧
    (2 * 5 - 1 = 9 ∧ 5 + 1 = 6 ∧ 9 * 2 = 3 * 6) := by norm_num
