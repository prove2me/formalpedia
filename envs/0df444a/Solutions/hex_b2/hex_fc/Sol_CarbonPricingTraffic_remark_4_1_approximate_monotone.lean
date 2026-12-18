-- Prove2me | solution 1 for CarbonPricingTraffic.remark_4_1_approximate_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:15.154376+00:00
-- url     : https://prove2.me/submissions/30d5a1eb-2ea3-4281-8651-59d220901016

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_fa.hex_de.Thm_CarbonPricingTraffic_remark_4_1_potential

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow)
    (Ψ : J → N.Flow → ℝ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (d : ℝ) (hd : 0 ≤ d)
    (hsand : ∀ j, ∀ x ∈ N.feasible, Ψ j x ≤ Inst.totalExt g j x ∧
      Inst.totalExt g j x ≤ (d + 1) * Ψ j x)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ g (α₁ • w)) (hx₂ : x₂ ∈ N.WE τ g (α₂ • w)) :
    ∑ j, w j * Inst.totalExt g j x₂ ≤ (d + 1) * ∑ j, w j * Inst.totalExt g j x₁ := by
  have hm := (remark_4_1_potential N τ Φ hΦ g Ψ hΨ w hw α₁ α₂ hα₁ hα x₁ x₂ hx₁ hx₂).1
  have hd1 : 0 ≤ d + 1 := by linarith
  calc ∑ j, w j * Inst.totalExt g j x₂ ≤ ∑ j, w j * ((d + 1) * Ψ j x₂) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsand j x₂ hx₂.1).2 (hw j)
    _ = (d + 1) * ∑ j, w j * Ψ j x₂ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (d + 1) * ∑ j, w j * Ψ j x₁ := mul_le_mul_of_nonneg_left hm hd1
    _ ≤ (d + 1) * ∑ j, w j * Inst.totalExt g j x₁ := by
        apply mul_le_mul_of_nonneg_left _ hd1
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsand j x₁ hx₁.1).1 (hw j)
