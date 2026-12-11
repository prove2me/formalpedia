-- Prove2me | solution 1 for QuantumGeneRegulation.T24_universal_bursting_silencing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:05.403368+00:00
-- url     : https://prove2.me/submissions/39de0510-671c-4da8-a039-3ee10a15daf2

import Mathlib.Tactic

theorem solution (A g d : Int) (hA : 2 ≤ A) (hg : 0 ≤ g) :
    0 < A * ((A + 2 * g) * (A + 2 * g + 2)) + (A - 2) * (d * d) := by
  have h1 : 0 < A := by linarith
  have h2 : 0 < A + 2 * g := by linarith
  have h3 : 0 < A + 2 * g + 2 := by linarith
  have : 0 ≤ (A - 2) * (d * d) := mul_nonneg (by linarith) (mul_self_nonneg d)
  have := mul_pos h1 (mul_pos h2 h3)
  linarith
