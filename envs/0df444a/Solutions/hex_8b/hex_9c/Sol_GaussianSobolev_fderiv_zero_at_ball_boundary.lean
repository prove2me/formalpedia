-- Prove2me | solution 1 for GaussianSobolev.fderiv_zero_at_ball_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:43.685441+00:00
-- url     : https://prove2.me/submissions/b5214be9-d510-4286-861d-d5676e1fa19c

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Theorems.hex_e1.hex_6f.Thm_GaussianSobolev_ball_containment_perp
import Theorems.hex_81.hex_83.Thm_GaussianSobolev_clm_zero_of_vanishes_inward

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} {f g : E n → ℝ} {x : E n}
    (hR : 0 < R) (hnorm_eq : ‖x‖ = R) (hx_ne : x ≠ 0)
    (h_zero_ball : ∀ y, ‖y‖ ≤ R → (f * g) y = 0)
    (hdiff_prod : DifferentiableAt ℝ (f * g) x) :
    fderiv ℝ (f * g) x = 0 := by
  have hxpos : 0 < ‖x‖ := by rw [hnorm_eq]; exact hR
  let L := fderiv ℝ (f * g) x
  have h_fderiv_at := hdiff_prod.hasFDerivAt
  -- Step 1: Show L(x) = 0 by approaching from direction -x (toward center)
  have hL_x : L x = 0 := by
    by_contra hne
    have hpos : 0 < ‖L x‖ := norm_pos_iff.mpr hne
    let ε : ℝ := ‖L x‖ / (2 * ‖x‖)
    have hε : 0 < ε := div_pos hpos (mul_pos (by norm_num) hxpos)
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (h_fderiv_at.isLittleO.def hε)
    let t := min (δ / (2 * ‖x‖)) (1/2)
    have ht_pos : 0 < t := lt_min (div_pos hδ_pos (mul_pos (by norm_num) hxpos)) (by norm_num)
    have ht_le : t ≤ 1/2 := min_le_right _ _
    have ht_small : t * ‖x‖ < δ := by
      calc t * ‖x‖ ≤ (δ / (2 * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hxpos.le
        _ = δ / 2 := by field_simp
        _ < δ := by linarith
    have h_in_ball : ‖(1 - t) • x‖ ≤ R := by
      have h_one_sub_t_nonneg : 0 ≤ 1 - t := by linarith
      simp only [norm_smul, Real.norm_of_nonneg h_one_sub_t_nonneg, hnorm_eq]
      have : 1 - t ≤ 1 := by linarith [ht_pos]
      calc (1 - t) * R ≤ 1 * R := mul_le_mul_of_nonneg_right this hR.le
        _ = R := one_mul R
    have h_zero : (f * g) ((1 - t) • x) = 0 := h_zero_ball _ h_in_ball
    have hdist : dist (x + (-(t • x))) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact ht_small
    have h1 : x + (-(t • x)) = (1 - t) • x := by module
    rw [h1] at hdist
    specialize hδ_prop hdist
    have h2 : (1 - t) • x - x = -(t • x) := by module
    have h3 : (f * g) ((1 - t) • x) - (f * g) x = 0 := by
      rw [h_zero, h_zero_ball x (by rw [hnorm_eq])]; ring
    have h4 : ‖(1 - t) • x - x‖ = t * ‖x‖ := by
      rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [h3, h4, h2, zero_sub, norm_neg] at hδ_prop
    have h5 : L (-(t • x)) = -(t * L x) := by simp only [map_neg, map_smul, smul_eq_mul]
    rw [h5, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, ← Real.norm_eq_abs (L x)] at hδ_prop
    have h6 : ε * (t * ‖x‖) = t * ‖L x‖ / 2 := by simp only [ε]; field_simp
    rw [h6] at hδ_prop
    linarith [mul_pos ht_pos hpos]
  -- Step 2: Show L(w) = 0 for any w ⊥ x
  have hL_perp : ∀ w : E n, @inner ℝ (E n) _ x w = 0 → L w = 0 := by
    intro w hw
    by_contra hLw_ne
    have hLw_pos : 0 < |L w| := abs_pos.mpr hLw_ne
    -- Use ε = |L w| / (4(‖x‖ + ‖w‖)) to get contradiction
    have hε : 0 < |L w| / (4 * (‖x‖ + ‖w‖ + 1)) := div_pos hLw_pos (by linarith [norm_nonneg x, norm_nonneg w])
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (h_fderiv_at.isLittleO.def hε)
    let t_ineq := R^2 / (R^2 + ‖w‖^2 + 1)
    have ht_ineq_pos : 0 < t_ineq := div_pos (sq_pos_of_pos hR) (by linarith [sq_nonneg R, sq_nonneg ‖w‖])
    let t := min (min (δ / (2 * (‖x‖ + ‖w‖ + 1))) (1/2)) t_ineq
    have ht_pos : 0 < t := lt_min (lt_min (div_pos hδ_pos (mul_pos (by norm_num)
      (by linarith [norm_nonneg x, norm_nonneg w]))) (by norm_num)) ht_ineq_pos
    have ht_le : t ≤ 1/2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have ht_le_ineq : t ≤ t_ineq := min_le_right _ _
    have ht_bound : t ≤ δ / (2 * (‖x‖ + ‖w‖ + 1)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h_neg_bound : ‖-x + w‖ ≤ ‖x‖ + ‖w‖ := by
      calc ‖-x + w‖ ≤ ‖-x‖ + ‖w‖ := norm_add_le _ _
        _ = ‖x‖ + ‖w‖ := by rw [norm_neg]
    have h_norm_bound : ‖t • (-x + w)‖ ≤ t * (‖x‖ + ‖w‖) := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_left h_neg_bound ht_pos.le
    have h_prod_lt : t * (‖x‖ + ‖w‖) < δ := by
      have h4 : ‖x‖ + ‖w‖ + 1 > 0 := by linarith [norm_nonneg x, norm_nonneg w]
      have h5 : ‖x‖ + ‖w‖ < ‖x‖ + ‖w‖ + 1 := by linarith
      have hstep1 : t * (‖x‖ + ‖w‖) ≤ (δ / (2 * (‖x‖ + ‖w‖ + 1))) * (‖x‖ + ‖w‖) := by
        apply mul_le_mul_of_nonneg_right ht_bound (by linarith [norm_nonneg x, norm_nonneg w])
      have hstep2 : (δ / (2 * (‖x‖ + ‖w‖ + 1))) * (‖x‖ + ‖w‖) < δ := by
        calc (δ / (2 * (‖x‖ + ‖w‖ + 1))) * (‖x‖ + ‖w‖)
            = δ * (‖x‖ + ‖w‖) / (2 * (‖x‖ + ‖w‖ + 1)) := by ring
          _ < δ * (‖x‖ + ‖w‖ + 1) / (2 * (‖x‖ + ‖w‖ + 1)) := by
            apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) h4)
            apply mul_lt_mul_of_pos_left h5 hδ_pos
          _ = δ / 2 := by field_simp
          _ < δ := by linarith
      linarith
    have h_norm_lt : ‖t • (-x + w)‖ < δ := by linarith
    have h_inside : ‖(1 - t) • x + t • w‖ < R := by
      have hw' : @inner ℝ (E n) _ x w = 0 := hw
      exact ball_containment_perp hR hnorm_eq hw' ht_pos ht_le ht_le_ineq
    have h_zero' : (f * g) ((1 - t) • x + t • w) = 0 := h_zero_ball _ (le_of_lt h_inside)
    have h_eq : x + t • (-x + w) = (1 - t) • x + t • w := by
      simp only [smul_add, smul_neg, sub_smul, one_smul]; module
    have hdist' : dist (x + t • (-x + w)) x < δ := by rwa [dist_eq_norm, add_sub_cancel_left]
    specialize hδ_prop hdist'
    rw [h_eq] at hδ_prop
    simp only [h_zero', h_zero_ball x (by rw [hnorm_eq]), sub_zero] at hδ_prop
    have h_arg_eq : (1 - t) • x + t • w - x = t • (-x + w) := by module
    rw [h_arg_eq] at hδ_prop
    have hLh : L (t • (-x + w)) = t • L w := by
      simp only [map_smul, map_add, map_neg, hL_x, neg_zero, zero_add]
    rw [hLh] at hδ_prop
    simp only [smul_eq_mul, zero_sub, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos ht_pos, norm_smul, Real.norm_of_nonneg ht_pos.le] at hδ_prop
    -- t * |L(w)| ≤ (|L(w)|/(4(‖x‖+‖w‖+1))) * t(‖x‖+‖w‖) ≤ t|L(w)|/4
    have h_bound : t * |L w| ≤ t * |L w| / 4 := by
      calc t * |L w| ≤ (|L w| / (4 * (‖x‖ + ‖w‖ + 1))) * (t * ‖-x + w‖) := hδ_prop
        _ ≤ (|L w| / (4 * (‖x‖ + ‖w‖ + 1))) * (t * (‖x‖ + ‖w‖ + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply mul_le_mul_of_nonneg_left _ ht_pos.le
          calc ‖-x + w‖ ≤ ‖x‖ + ‖w‖ := h_neg_bound
            _ ≤ ‖x‖ + ‖w‖ + 1 := by linarith
        _ = t * |L w| / 4 := by field_simp
    nlinarith [mul_pos ht_pos hLw_pos]
  -- Step 3: Apply the decomposition lemma
  exact clm_zero_of_vanishes_inward hx_ne L hL_x hL_perp
end GaussianSobolev
