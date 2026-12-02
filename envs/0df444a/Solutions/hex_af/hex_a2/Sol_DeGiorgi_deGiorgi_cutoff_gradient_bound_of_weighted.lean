-- Prove2me | solution 1 for DeGiorgi.deGiorgi_cutoff_gradient_bound_of_weighted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:59.199854+00:00
-- url     : https://prove2.me/submissions/981beceb-e976-4129-8a47-109d435877b3

import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_da.hex_5e.Thm_DeGiorgi_deGiorgiCutoffTestWitnessWeighted_grad
import Theorems.hex_a1.hex_14.Thm_DeGiorgi_deGiorgi_norm_fderivVec_eq_norm_fderiv
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6c.hex_ca.Thm_DeGiorgi_positivePartSub_nonneg
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {x₀ : E} {s k Cη Cw : ℝ}
    (hCw : 0 ≤ Cw)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hweighted :
      ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        4 * Cw *
          ∫ x in Metric.ball x₀ s,
            ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume) :
    let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
      deGiorgiCutoffTestWitnessWeighted
        isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound
    ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
      (8 * (Cw + 1) * Cη ^ 2) *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
  dsimp
  let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) :=
    deGiorgiCutoffTestWitnessWeighted
      isOpen_ball hw_trunc hη (by norm_num) hCη hη_bound hη_grad_bound
  have hhwφ_int :
      Integrable (fun x => ‖hwφ.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwφ.weakGrad_norm_memLp.integrable_sq
  have htrunc_sq_int :
      Integrable (fun x => ‖hw_trunc.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hw_trunc.weakGrad_norm_memLp.integrable_sq
  have hpos_sq_int :
      Integrable (fun x => |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hw_trunc.memLp.integrable_sq
  have hweighted_int :
      Integrable (fun x => η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    refine Integrable.mono' htrunc_sq_int ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          htrunc_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hηx_nonneg : 0 ≤ η x := hη_nonneg x
      have hηx_le_one : η x ≤ 1 := by
        simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
      have hηx_sq_le_one : η x ^ 2 ≤ 1 := by nlinarith
      have hgw_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hprod_nonneg : 0 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hle : η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by
        nlinarith
      simpa [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg, abs_of_nonneg hgw_nonneg] using hle
  have hgrad_term_int :
      Integrable (fun x => ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    refine Integrable.mono' (hpos_sq_int.const_mul (Cη ^ 2)) ?_ ?_
    · exact
        ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow 2).aemeasurable).mul
          hpos_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
        exact sq_le_sq.mpr (by
          simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
      have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
      have hterm_nonneg :
          0 ≤ ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 := by positivity
      have hle :
          ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ≤
            Cη ^ 2 * |positivePartSub u k x| ^ 2 :=
        mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hgrad_term_bound :
      ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume ≤
        Cη ^ 2 * ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
    calc
      ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume
          ≤ ∫ x in Metric.ball x₀ s, Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
            refine integral_mono_ae hgrad_term_int (hpos_sq_int.const_mul (Cη ^ 2)) ?_
            refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
            filter_upwards with x hx
            have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
              exact sq_le_sq.mpr (by
                simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
            have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      _ = Cη ^ 2 * ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            rw [integral_const_mul]
  have hpointwise :
      ∀ x,
        ‖hwφ.weakGrad x‖ ^ 2 ≤
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
    intro x
    let a : E := η x ^ 2 • hw_trunc.weakGrad x
    let b : E := (2 * η x * positivePartSub u k x) • deGiorgiFderivVec η x
    have hdecomp : hwφ.weakGrad x = a + b := by
      simp [hwφ, a, b, deGiorgiCutoffTestWitnessWeighted_grad]
    have hnorm_sq :
        ‖hwφ.weakGrad x‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      rw [hdecomp]
      calc
        ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
          exact sq_le_sq.mpr (by
            have hsum_nonneg : 0 ≤ ‖a‖ + ‖b‖ := by positivity
            simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hsum_nonneg] using norm_add_le a b)
        _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hηx_nonneg : 0 ≤ η x := hη_nonneg x
    have hηx_le_one : η x ≤ 1 := by
      simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
    have hηx_sq_le_one : η x ^ 2 ≤ 1 := by nlinarith
    have htrunc_nonneg : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
    have ha_sq :
        ‖a‖ ^ 2 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
      calc
        ‖a‖ ^ 2 = (η x ^ 2) ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
          dsimp [a]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (η x))]
          ring
        _ ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by
          have hη_four_le : (η x ^ 2) ^ 2 ≤ η x ^ 2 := by nlinarith
          have hgw_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right hη_four_le hgw_nonneg
    have hb_sq :
        ‖b‖ ^ 2 ≤ 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
      calc
        ‖b‖ ^ 2
            = (2 * η x * positivePartSub u k x) ^ 2 * ‖deGiorgiFderivVec η x‖ ^ 2 := by
                dsimp [b]
                rw [norm_smul, Real.norm_eq_abs]
                have hcoeff_nonneg : 0 ≤ 2 * η x * positivePartSub u k x := by positivity
                rw [abs_of_nonneg hcoeff_nonneg]
                ring
        _ ≤ (2 * η x * positivePartSub u k x) ^ 2 * Cη ^ 2 := by
              have hnorm_sq_le : ‖deGiorgiFderivVec η x‖ ^ 2 ≤ Cη ^ 2 := by
                rw [deGiorgi_norm_fderivVec_eq_norm_fderiv]
                exact sq_le_sq.mpr (by
                  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
              have hcoeff_nonneg : 0 ≤ (2 * η x * positivePartSub u k x) ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_left hnorm_sq_le hcoeff_nonneg
        _ ≤ 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
              have hcoeff_le :
                  (2 * η x * positivePartSub u k x) ^ 2 ≤ 4 * (positivePartSub u k x) ^ 2 := by
                nlinarith
              have hCη_sq_nonneg : 0 ≤ Cη ^ 2 := sq_nonneg Cη
              calc
                (2 * η x * positivePartSub u k x) ^ 2 * Cη ^ 2
                    ≤ (4 * (positivePartSub u k x) ^ 2) * Cη ^ 2 :=
                      mul_le_mul_of_nonneg_right hcoeff_le hCη_sq_nonneg
                _ = 4 * Cη ^ 2 * |positivePartSub u k x| ^ 2 := by
                      rw [abs_of_nonneg htrunc_nonneg]
                      ring
    nlinarith
  have hupper_int :
      Integrable
        (fun x =>
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    exact (hweighted_int.const_mul 2).add (hpos_sq_int.const_mul (8 * Cη ^ 2))
  have hmain :
      ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ s,
          2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
            8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
    refine integral_mono_ae hhwφ_int hupper_int ?_
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hx
    exact hpointwise x
  have hweighted' :
      2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        8 * Cw * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
    calc
      2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
          ≤ 2 * (4 * Cw *
              ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume) := by
                gcongr
      _ = 8 * Cw *
            ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
              ring
      _ ≤ 8 * Cw * (Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume) := by
              gcongr
      _ = 8 * Cw * Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
              ring
  calc
    ∫ x in Metric.ball x₀ s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume
        ≤ ∫ x in Metric.ball x₀ s,
            2 * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) +
              8 * Cη ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := hmain
    _ = 2 * ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume +
          8 * Cη ^ 2 *
            ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            rw [integral_add (hweighted_int.const_mul 2) (hpos_sq_int.const_mul (8 * Cη ^ 2))]
            rw [integral_const_mul, integral_const_mul]
    _ ≤ 8 * Cw * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume +
        8 * Cη ^ 2 *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            gcongr
    _ = (8 * (Cw + 1) * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
            ring
end DeGiorgi
