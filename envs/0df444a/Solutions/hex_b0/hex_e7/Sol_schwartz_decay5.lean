-- Prove2me | solution 1 for schwartz_decay5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:53.216164+00:00
-- url     : https://prove2.me/submissions/e02347df-94eb-4e7d-86c1-e629cebf436d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_c1.hex_7f.Thm_one_add_pow_five_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : 𝓢(ℂ, ℂ)) : ∃ D, ∀ ξ, ‖F ξ‖ ≤ D * (1 + ‖ξ‖) ^ (-5 : ℝ) := by
  obtain ⟨C0, hC00, hC0⟩ := F.decay 0 0
  obtain ⟨C5, hC50, hC5⟩ := F.decay 5 0
  refine ⟨32 * (C0 + C5), fun ξ => ?_⟩
  have h0 := hC0 ξ
  have h5 := hC5 ξ
  rw [norm_iteratedFDeriv_zero] at h0 h5
  rw [pow_zero, one_mul] at h0
  have hp : 0 < 1 + ‖ξ‖ := by positivity
  have e : (1 + ‖ξ‖) ^ (-5 : ℝ) = ((1 + ‖ξ‖) ^ 5)⁻¹ := by
    rw [Real.rpow_neg hp.le]; norm_cast
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have := one_add_pow_five_le ‖ξ‖ (norm_nonneg _)
  calc ‖F ξ‖ * (1 + ‖ξ‖) ^ 5 ≤ ‖F ξ‖ * (32 * (1 + ‖ξ‖ ^ 5)) := by gcongr
    _ = 32 * (‖F ξ‖ + ‖ξ‖ ^ 5 * ‖F ξ‖) := by ring
    _ ≤ 32 * (C0 + C5) := by gcongr
