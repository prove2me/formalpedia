-- Prove2me | solution 1 for Auto.ennreal_chain_root_le_of_real_bound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:52:15.387535+00:00
-- url     : https://prove2.me/submissions/8f600551-b7a3-4ad2-8222-2c304ec420fc

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) {r C q : ℝ}
    (hr : 0 < r)
    (hsum : (∑ j : Fin J, ‖a (N j.succ) - a (N j.castSucc)‖ ^ r) ≤ C ^ r * q) :
    (∑ j : Fin J,
      (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ r) ^ r⁻¹ ≤
      (ENNReal.ofReal (C ^ r * q)) ^ r⁻¹ := by
  have h1 : ∀ x : B, ((‖x‖₊ : ℝ≥0∞)) ^ r = ENNReal.ofReal (‖x‖ ^ r) := by
    intro x
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le]
    simp
  simp only [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsum) (by positivity)
