-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.linearExponentialEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:55.110885+00:00
-- url     : https://prove2.me/submissions/6e7fc6e5-93d0-41d4-ae79-9783f7bef842

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem solution (b : ℝ) (hb : 0 ≤ b) :
    ∀ z ≥ -b, |z| ≤ (b+1)*(1+Real.exp z) := by
  intro z hz
  have hC : 0 ≤ b+1 := by linarith
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h]
    have hZ : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have H := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ b+1 by linarith) (Real.exp_nonneg z)
    exact hZ.trans ((by simpa only [one_mul] using H : Real.exp z ≤ (b+1)*Real.exp z).trans
      (by nlinarith [mul_nonneg hC (Real.exp_nonneg z)]))
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith [mul_nonneg hC (Real.exp_nonneg z)]
