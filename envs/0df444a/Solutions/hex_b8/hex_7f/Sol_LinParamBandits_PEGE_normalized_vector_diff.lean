-- Prove2me | solution 1 for LinParamBandits.PEGE.normalized_vector_diff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:37:39.000025+00:00
-- url     : https://prove2.me/submissions/cd9118f8-d986-414d-b4b6-4d159c709f99

import Mathlib
import Definitions.hex_2a.hex_dd.Def_LinParamBandits_PEGE_Model

open MeasureTheory ProbabilityTheory

lemma LinParamBandits.PEGE.normalized_diff_aux {r : ℕ} (z w : LinParamBandits.LowerBound.Vec r)
    (hz : z ≠ 0) (hle : ‖z‖ ≤ ‖w‖) :
    ‖‖w‖⁻¹ • w - ‖z‖⁻¹ • z‖ ≤ 2 * ‖w - z‖ / ‖w‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw' : 0 < ‖w‖ := lt_of_lt_of_le hz' hle
  have hsplit : ‖w‖⁻¹ • w - ‖z‖⁻¹ • z = ‖w‖⁻¹ • (w - z) + (‖w‖⁻¹ - ‖z‖⁻¹) • z := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖w‖⁻¹ • (w - z)‖ = ‖w - z‖ / ‖w‖ := by
    rw [norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  have h2 : ‖(‖w‖⁻¹ - ‖z‖⁻¹) • z‖ = (‖w‖ - ‖z‖) / ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos]
    · field_simp; ring
    · rw [sub_nonpos]; exact inv_anti₀ hz' hle
  have h3 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
  rw [hsplit]
  calc ‖‖w‖⁻¹ • (w - z) + (‖w‖⁻¹ - ‖z‖⁻¹) • z‖
      ≤ ‖‖w‖⁻¹ • (w - z)‖ + ‖(‖w‖⁻¹ - ‖z‖⁻¹) • z‖ := norm_add_le _ _
    _ = ‖w - z‖ / ‖w‖ + (‖w‖ - ‖z‖) / ‖w‖ := by rw [h1, h2]
    _ ≤ 2 * ‖w - z‖ / ‖w‖ := by
      rw [← add_div, mul_comm, mul_two]
      exact div_le_div_of_nonneg_right (by linarith) hw'.le

theorem solution {r : ℕ} (e : LinParamBandits.LowerBound.Vec r) (he : ‖e‖ = 1) (z w : LinParamBandits.LowerBound.Vec r)
    (hzw : ¬(z = 0 ∧ w = 0)) :
    ‖LinParamBandits.PEGE.normalize e w - LinParamBandits.PEGE.normalize e z‖ ≤ 2 * ‖w - z‖ / max ‖z‖ ‖w‖ := by
  unfold LinParamBandits.PEGE.normalize
  by_cases hz : z = 0
  · have hw : w ≠ 0 := fun h => hzw ⟨hz, h⟩
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
    subst hz
    simp only [hw, if_false, if_true, norm_zero, sub_zero, max_eq_right hw'.le]
    rw [mul_div_assoc, div_self hw'.ne', mul_one]
    calc ‖‖w‖⁻¹ • w - e‖ ≤ ‖‖w‖⁻¹ • w‖ + ‖e‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne', he]; norm_num
  by_cases hw : w = 0
  · have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    subst hw
    simp only [hz, if_false, if_true, norm_zero, zero_sub, norm_neg, max_eq_left hz'.le]
    rw [mul_div_assoc, div_self hz'.ne', mul_one]
    calc ‖e - ‖z‖⁻¹ • z‖ ≤ ‖e‖ + ‖‖z‖⁻¹ • z‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne', he]; norm_num
  simp only [hz, hw, if_false]
  rcases le_total ‖z‖ ‖w‖ with hle | hle
  · rw [max_eq_right hle]
    exact LinParamBandits.PEGE.normalized_diff_aux z w hz hle
  · rw [max_eq_left hle, norm_sub_rev w z, norm_sub_rev]
    exact LinParamBandits.PEGE.normalized_diff_aux w z hw hle
