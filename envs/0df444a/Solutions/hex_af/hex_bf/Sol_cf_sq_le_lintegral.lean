-- Prove2me | solution 1 for cf_sq_le_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:17.261068+00:00
-- url     : https://prove2.me/submissions/fe55ec8b-859c-41b8-b4d3-f1ba68c5ac3f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_9f.hex_8e.Thm_hasSum_sq_cf

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {h : ℝ → ℂ} (hc : Continuous h) (hp : Function.Periodic h (2 * π))
    (n : ℤ) :
    ENNReal.ofReal (‖cf h n‖ ^ 2) ≤
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioo (-π) π, ‖h θ‖ₑ ^ 2 := by
  have h1 : ‖cf h n‖ ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖h θ‖ ^ 2 :=
    le_hasSum (hasSum_sq_cf hc) n (fun _ _ => sq_nonneg _)
  have hp2 : Function.Periodic (fun θ => ‖h θ‖ ^ 2) (2 * π) := fun θ => by simp only [hp θ]
  have h2 : ∫ θ in (0 : ℝ)..2 * π, ‖h θ‖ ^ 2 = ∫ θ in Ioo (-π) π, ‖h θ‖ ^ 2 := by
    have := hp2.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at this
    rw [this, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  have h3 : ENNReal.ofReal (∫ θ in Ioo (-π) π, ‖h θ‖ ^ 2) = ∫⁻ θ in Ioo (-π) π, ‖h θ‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun θ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    · exact ((hc.norm.pow 2).integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
    · exact Filter.Eventually.of_forall fun θ => sq_nonneg _
  rw [← h3, ← ENNReal.ofReal_mul (by positivity), ← h2]
  exact ENNReal.ofReal_le_ofReal h1
