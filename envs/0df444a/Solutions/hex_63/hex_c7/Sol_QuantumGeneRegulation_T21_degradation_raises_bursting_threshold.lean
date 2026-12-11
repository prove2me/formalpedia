-- Prove2me | solution 1 for QuantumGeneRegulation.T21_degradation_raises_bursting_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:06:02.651423+00:00
-- url     : https://prove2.me/submissions/cb3ffa9e-e63b-488b-aa63-5a8909b05bae

import Mathlib.Tactic

theorem solution (A g : Int) (hA : 1 ≤ A) (hg : 0 < g) :
    A * (A * (A + 2)) < A * ((A + 2 * g) * (A + 2 * g + 2)) := by
  have h : A * (A + 2) < (A + 2 * g) * (A + 2 * g + 2) := by nlinarith
  exact mul_lt_mul_of_pos_left h (by linarith)
