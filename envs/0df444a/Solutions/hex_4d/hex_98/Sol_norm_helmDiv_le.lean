-- Prove2me | solution 1 for norm_helmDiv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:14.841513+00:00
-- url     : https://prove2.me/submissions/58fb1b1e-b91a-42c4-826a-38530f773a95

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_ba.hex_26.Thm_schwartz_lipschitz
public import Theorems.hex_b0.hex_e7.Thm_schwartz_decay5
public import Theorems.hex_6e.hex_24.Thm_norm_le_dist_circle
public import Theorems.hex_f4.hex_94.Thm_abs_helmSymb_ge
public import Theorems.hex_2b.hex_2a.Thm_helmSymb_ge_far

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) (F : 𝓢(ℂ, ℂ))
    (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → F ξ = 0) :
    ∃ C, ∀ ξ, ‖helmDiv k F ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-5 : ℝ) := by
  obtain ⟨L, hL0, hL⟩ := schwartz_lipschitz F
  obtain ⟨D, hD⟩ := schwartz_decay5 F
  have hp := Real.pi_pos
  have hr0 : 0 < k / (2 * π) := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = max (k / π) 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ le_max_right _ _
  refine ⟨L / (2 * π * k) * (1 + R) ^ 5 + |D|, fun ξ => ?_⟩
  have hq : 0 < 1 + ‖ξ‖ := by positivity
  have hw : 0 < (1 + ‖ξ‖) ^ (-5 : ℝ) := Real.rpow_pos_of_pos hq _
  have e : (1 + ‖ξ‖) ^ (-5 : ℝ) = ((1 + ‖ξ‖) ^ 5)⁻¹ := by
    rw [Real.rpow_neg hq.le]; norm_cast
  unfold helmDiv
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  by_cases hP : helmSymb k ξ = 0
  · rw [hP, abs_zero, div_zero]; positivity
  have hPpos : 0 < |helmSymb k ξ| := abs_pos.2 hP
  rcases le_total R ‖ξ‖ with hfar | hnear
  · have h1 : k / π ≤ ‖ξ‖ := (hR ▸ le_max_left _ _ : k / π ≤ R).trans hfar
    have h2 : 1 ≤ ‖ξ‖ := hR1.trans hfar
    have h3 := helmSymb_ge_far hk h1
    have h4 : 1 ≤ |helmSymb k ξ| := by
      have h5 : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ h2
      have h6 : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
      have : 1 ≤ 3 * π ^ 2 * ‖ξ‖ ^ 2 := by nlinarith
      rw [abs_of_pos (by linarith)]; linarith
    calc ‖F ξ‖ / |helmSymb k ξ| ≤ ‖F ξ‖ := div_le_self (norm_nonneg _) h4
      _ ≤ D * (1 + ‖ξ‖) ^ (-5 : ℝ) := hD ξ
      _ ≤ |D| * (1 + ‖ξ‖) ^ (-5 : ℝ) := by gcongr; exact le_abs_self D
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · have hd : 0 < |‖ξ‖ - k / (2 * π)| := by
      refine abs_pos.2 fun hc => hP ?_
      have : ‖ξ‖ = k / (2 * π) := by linarith
      unfold helmSymb; rw [this]; field_simp; ring
    have h1 : ‖F ξ‖ / |helmSymb k ξ| ≤ L / (2 * π * k) := by
      rw [div_le_div_iff₀ hPpos (by positivity)]
      have h5 := norm_le_dist_circle hr0 hL hvan ξ
      have h6 := abs_helmSymb_ge hk ξ
      calc ‖F ξ‖ * (2 * π * k) ≤ L * |‖ξ‖ - k / (2 * π)| * (2 * π * k) := by gcongr
        _ = L * (2 * π * k * |‖ξ‖ - k / (2 * π)|) := by ring
        _ ≤ L * |helmSymb k ξ| := by gcongr
    have h2 : 1 ≤ (1 + R) ^ 5 * (1 + ‖ξ‖) ^ (-5 : ℝ) := by
      rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hq.le (by linarith) 5
    calc ‖F ξ‖ / |helmSymb k ξ| ≤ L / (2 * π * k) := h1
      _ ≤ L / (2 * π * k) * ((1 + R) ^ 5 * (1 + ‖ξ‖) ^ (-5 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = L / (2 * π * k) * (1 + R) ^ 5 * (1 + ‖ξ‖) ^ (-5 : ℝ) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
