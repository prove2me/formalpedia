-- Prove2me | solution 1 for Noba2021.Bridges.derivativeOnConstantRight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:00:48.600516+00:00
-- url     : https://prove2.me/submissions/16904b83-cf34-4987-b0bf-fef45b49a5d2

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a c : ℝ) (hf : ∀ x ≥ a, f x = c) :
    ∀ x ≥ a, deriv f x = 0 := by
  intro x hx
  by_cases h : DifferentiableAt ℝ f x
  · have H : HasDerivWithinAt f 0 (Ici x) x :=
      ((hasDerivAt_const x c).hasDerivWithinAt).congr
        (fun y hy => hf y (hx.trans hy)) (hf x hx)
    exact (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
      (H.derivWithin (uniqueDiffWithinAt_Ici x))
  · exact deriv_zero_of_not_differentiableAt h
