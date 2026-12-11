-- Prove2me | solution 1 for QuantumBiologicalClocks.T24_c_alpha_strictly_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:38.652785+00:00
-- url     : https://prove2.me/submissions/5acd2653-fd0f-4aab-9cff-207eee02f30f

import Mathlib.Tactic

theorem solution (a1 a2 : Int) (_h1 : 0 ≤ a1) (h12 : a1 < a2) :
    (3 + a2) * (1 + a1) < (3 + a1) * (1 + a2) := by
  first | omega | nlinarith [sq_nonneg 1] | (constructor <;> omega) | norm_num
