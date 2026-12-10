-- Prove2me | solution 1 for QuantumImmunology.T34_mimicry_pythagorean_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:40:06.66855+00:00
-- url     : https://prove2.me/submissions/fcd461cc-d76c-465a-9bb6-8e1672057db4

import Mathlib.Tactic.NormNum
theorem solution :
    ((-13 : Int) * 1 + 6 * 3 = 5 * 1) ∧
    (6 * 1 + 3 * 3 = 5 * 3) ∧
    (1 * 1 + 3 * 3 = 10) := by norm_num
