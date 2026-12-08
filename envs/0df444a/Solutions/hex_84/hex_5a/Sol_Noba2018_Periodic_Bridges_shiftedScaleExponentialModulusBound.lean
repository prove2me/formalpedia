-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.shiftedScaleExponentialModulusBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:40.471169+00:00
-- url     : https://prove2.me/submissions/d691a61c-82ff-46b8-a97c-31d5c9f111e1

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (x s M : ℝ) (hx : 0 ≤ x)
    (hW : ∀ z ≥ 0, 0 ≤ W z)
    (hG : ∀ z ≥ 0, W z ≤ M*Real.exp (s*z)) :
    ∃ C > 0, ∀ z ≥ -x, |W (x+z)-W x| ≤ C*(1+Real.exp (s*z)) := by
  let C := 1+|M*Real.exp (s*x)|+W x
  have hc : 0 < C := by dsimp [C]; linarith [abs_nonneg (M*Real.exp (s*x)),hW x hx]
  refine ⟨C,hc,?_⟩
  intro z hz
  have hxz : 0 ≤ x+z := by linarith
  have h₀ : |W (x+z)-W x| ≤ W (x+z)+W x := by
    exact abs_le.mpr ⟨by linarith [hW (x+z) hxz],by linarith [hW x hx]⟩
  have h₁ : W (x+z) ≤ C*Real.exp (s*z) := by
    have H := hG (x+z) hxz
    rw [mul_add,Real.exp_add,← mul_assoc] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self (M*Real.exp (s*x))).trans (by dsimp [C]; linarith [hW x hx])) (Real.exp_nonneg _))
  have h₂ : W x ≤ C := by dsimp [C]; linarith [abs_nonneg (M*Real.exp (s*x))]
  exact h₀.trans ((add_le_add h₁ h₂).trans_eq (by ring))
