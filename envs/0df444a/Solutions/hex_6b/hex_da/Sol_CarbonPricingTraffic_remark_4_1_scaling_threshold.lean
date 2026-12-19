-- Prove2me | solution 1 for CarbonPricingTraffic.remark_4_1_scaling_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:46:04.507333+00:00
-- url     : https://prove2.me/submissions/cb69ed9e-b3f8-461d-b0ac-6970ecd11262

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_e3.hex_62.Thm_CarbonPricingTraffic_remark_4_1
import Theorems.hex_31.hex_cc.Thm_CarbonPricingTraffic_remark_4_1_minimal_scaling

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (b : ℝ)
    (hb : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) (t • w),
      ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      (∃ x ∈ N.WE τ (Inst.constExt g0) (t₀ • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) ∧
      (∀ t : ℝ, 0 ≤ t → t < t₀ → ∀ x ∈ N.WE τ (Inst.constExt g0) (t • w),
        b < ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x) ∧
      ∀ t : ℝ, t₀ < t → ∀ x ∈ N.WE τ (Inst.constExt g0) (t • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b := by
  obtain ⟨t₀, ⟨ht₀, x₀, hx₀, hx₀b⟩, hmin⟩ := remark_4_1_minimal_scaling N τ hτ g0 w b hb
  refine ⟨t₀, ht₀, ⟨x₀, hx₀, hx₀b⟩, fun t ht hlt x hx => ?_, fun t hlt x hx => ?_⟩
  · by_contra hle
    push Not at hle
    exact absurd (hmin t ht ⟨x, hx, hle⟩) (not_le.mpr hlt)
  · obtain ⟨hmono, -⟩ := remark_4_1 N τ Φ hΦ g0 hg0 w hw t₀ t ht₀ hlt x₀ x hx₀ hx
    linarith
