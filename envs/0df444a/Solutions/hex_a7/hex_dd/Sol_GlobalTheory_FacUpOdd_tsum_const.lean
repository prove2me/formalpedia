-- Prove2me | solution 1 for GlobalTheory.FacUpOdd.tsum_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:30:31.685237+00:00
-- url     : https://prove2.me/submissions/3d33a1c9-bc85-42bc-b893-0421ca3a3d01

import Mathlib

theorem solution (p : ℕ) (hp : 1 < p) (q : ℝ) :
    ∑' i : ℕ, (p : ℝ) ^ (-((i : ℝ) + 1)) * q = q / ((p : ℝ) - 1) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have key : ∀ i : ℕ, (p : ℝ) ^ (-((i : ℝ) + 1)) = (p:ℝ)⁻¹ * ((p:ℝ)⁻¹) ^ i := by
    intro i
    rw [show -((i:ℝ)+1) = -((i+1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hp0.le, Real.rpow_natCast]
    rw [pow_succ, mul_inv, inv_pow]; ring
  simp_rw [key]
  have hr : ‖(p:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0)]
    exact inv_lt_one_of_one_lt₀ hp'
  have := (hasSum_geometric_of_norm_lt_one hr).mul_left ((p:ℝ)⁻¹ * q)
  have e : ∀ i : ℕ, (p:ℝ)⁻¹ * ((p:ℝ)⁻¹) ^ i * q = (p:ℝ)⁻¹ * q * ((p:ℝ)⁻¹) ^ i := fun i => by ring
  simp_rw [e]
  rw [this.tsum_eq]
  have : (p:ℝ) - 1 ≠ 0 := by linarith
  field_simp
