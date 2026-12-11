-- Prove2me | solution 1 for QuantumGeneRegulation.T33_unified_nogo_three_quarters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:03.587009+00:00
-- url     : https://prove2.me/submissions/64ab4fb7-3e1b-4165-9165-be198c4fc90b

import Mathlib.Tactic

theorem solution (A d : Int) (hA : 1 ≤ A) :
    (2 ≤ A → A * A * (2 - A) ≤ d * d * (2 + A)) ∧
    (1 ≤ d * d → A * A * (2 - A) < d * d * (2 + A)) := by
  have hd : 0 ≤ d * d := mul_self_nonneg d
  constructor
  · intro h2
    have : 0 ≤ A * A * (A - 2) := by positivity
    nlinarith [mul_nonneg hd (by linarith : (0:Int) ≤ 2 + A)]
  · intro h1
    rcases (by omega : A = 1 ∨ 2 ≤ A) with rfl | h2
    · nlinarith
    · have : 0 ≤ A * A * (A - 2) := by
        have : 0 ≤ A - 2 := by linarith
        positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0:Int) ≤ 2 + A)]
