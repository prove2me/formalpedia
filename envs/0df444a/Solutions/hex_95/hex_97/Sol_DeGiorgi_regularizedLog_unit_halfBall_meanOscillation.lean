-- Prove2me | solution 1 for DeGiorgi.regularizedLog_unit_halfBall_meanOscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:35:47.711595+00:00
-- url     : https://prove2.me/submissions/233d9224-6c3d-4fef-b351-6e884a29e8d8

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_ba.hex_d5.Thm_DeGiorgi_C_poinc_val_pos
import Theorems.hex_c5.hex_49.Thm_DeGiorgi_Cutoff_exists
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_c0.hex_be.Thm_DeGiorgi_HasCampanatoBound_nonneg
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_40.hex_50.Thm_DeGiorgi_crossover_average_abs_sub_average_ball_le_grad_lpNorm_two
import Theorems.hex_67.hex_bc.Thm_DeGiorgi_isSupersolution_memW1p
import Theorems.hex_e0.hex_9f.Thm_DeGiorgi_log_gradient_bound_eps
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_08.hex_08.Thm_DeGiorgi_regularizedLogWitness_grad
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    let v := regularizedLogFun (u := u) hε
    (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
        |v x - ⨍ y in Metric.ball (0 : E) (1 / 2 : ℝ), v y ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
  intro v
  let Ω : Set E := Metric.ball (0 : E) 1
  let Bhalf : Set E := Metric.ball (0 : E) (1 / 2 : ℝ)
  let hw_u : MemW1pWitness 2 u Ω :=
    (isSupersolution_memW1p hsuper).someWitness
  let hw_v : MemW1pWitness 2 v Ω := by
    simpa [v, Ω] using regularizedLogWitness (Ω := Ω) Metric.isOpen_ball hu_pos hw_u hε
  let hw_v_half : MemW1pWitness 2 v Bhalf :=
    hw_v.restrict Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
  obtain ⟨η, _⟩ := Cutoff.exists (d := d) (0 : E)
    (r := (1 / 2 : ℝ)) (R := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hη_cs : HasCompactSupport η.toFun := by
    apply HasCompactSupport.intro' (K := Metric.closedBall (0 : E) (3 / 4 : ℝ))
    · exact isCompact_closedBall (0 : E) (3 / 4 : ℝ)
    · exact isClosed_closedBall
    · intro x hx
      exact zero_outside_of_tsupport_subset (Ω := Metric.closedBall (0 : E) (3 / 4 : ℝ))
        η.support_subset hx
  have hη_sub : tsupport η.toFun ⊆ Ω := by
    exact η.support_subset.trans (Metric.closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1))
  have hlog :=
    log_gradient_bound_eps (Ω := Ω) Metric.isOpen_ball A.1 hu_pos hsuper
      η.smooth hη_cs hη_sub hw_u hε
  have hfactor_meas :
      AEStronglyMeasurable
        (fun x => η.toFun x ^ 2 / (u x + ε) ^ 2)
        (volume.restrict Ω) := by
    have hη_meas : Measurable η.toFun := η.smooth.continuous.measurable
    have hnum_ae :
        AEStronglyMeasurable (fun x => η.toFun x ^ 2) (volume.restrict Ω) :=
      (hη_meas.pow_const 2).aestronglyMeasurable
    have hden_ae :
        AEStronglyMeasurable (fun x => ((u x + ε) ^ 2)⁻¹) (volume.restrict Ω) := by
      have hden_ae' :
          AEMeasurable (fun x => ((u x + ε) ^ 2)⁻¹) (volume.restrict Ω) := by
        exact AEMeasurable.inv (((hw_u.memLp.aestronglyMeasurable.add_const ε).pow 2).aemeasurable)
      exact hden_ae'.aestronglyMeasurable
    simpa [div_eq_mul_inv, Pi.mul_def] using hnum_ae.mul hden_ae
  have hfactor_bound :
      ∀ᵐ x ∂(volume.restrict Ω), |η.toFun x ^ 2 / (u x + ε) ^ 2| ≤ 1 / ε ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hηsq_le : η.toFun x ^ 2 ≤ 1 := by
      have hη_nonneg : 0 ≤ η.toFun x := η.nonneg x
      have hη_le : η.toFun x ≤ 1 := η.le_one x
      nlinarith
    have hux : 0 < u x := hu_pos x hx
    have hfrac :
        η.toFun x ^ 2 / (u x + ε) ^ 2 ≤ 1 / ε ^ 2 := by
      have hden : ε ^ 2 ≤ (u x + ε) ^ 2 := by
        nlinarith [hux, hε]
      have hinv :
          1 / (u x + ε) ^ 2 ≤ 1 / ε ^ 2 := by
        exact one_div_le_one_div_of_le (by positivity) hden
      have hmono :
          η.toFun x ^ 2 / (u x + ε) ^ 2 ≤ 1 / (u x + ε) ^ 2 := by
        exact div_le_div_of_nonneg_right hηsq_le (sq_nonneg (u x + ε))
      exact hmono.trans hinv
    have hnonneg : 0 ≤ η.toFun x ^ 2 / (u x + ε) ^ 2 := by positivity
    rw [abs_of_nonneg hnonneg]
    exact hfrac
  have hweight_int :
      IntegrableOn
        (fun x => η.toFun x ^ 2 / (u x + ε) ^ 2 * ‖hw_u.weakGrad x‖ ^ 2)
        Ω volume := by
    simpa [IntegrableOn, Ω, mul_assoc, mul_left_comm, mul_comm] using
      (hw_u.weakGrad_norm_memLp.integrable_sq).bdd_mul
        (c := 1 / ε ^ 2) hfactor_meas hfactor_bound
  have hhalf_eq :
      ∫ x in Bhalf, ‖hw_v_half.weakGrad x‖ ^ 2 ∂volume =
        ∫ x in Bhalf, η.toFun x ^ 2 / (u x + ε) ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 ∂volume := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hxΩ : x ∈ Ω := Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx
    have hux : 0 < u x := hu_pos x hxΩ
    have hvec :
        hw_v_half.weakGrad x = (-(1 / (u x + ε))) • hw_u.weakGrad x := by
      have hgrad := regularizedLogWitness_grad (Ω := Ω) Metric.isOpen_ball hu_pos hw_u hε
      ext i
      simpa [hw_v_half, hw_v, MemW1pWitness.restrict, Pi.smul_apply, smul_eq_mul] using
        hgrad x hxΩ i
    have hηx : η.toFun x = 1 := η.eq_one x hx
    calc
      ‖hw_v_half.weakGrad x‖ ^ 2
          = (1 / (u x + ε)) ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 := by
              rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_pos (one_div_pos.mpr (by linarith : 0 < u x + ε))]
              ring
      _ = η.toFun x ^ 2 / (u x + ε) ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 := by
            rw [hηx]
            field_simp [show u x + ε ≠ 0 by linarith]
  have hhalf_le :
      ∫ x in Bhalf, η.toFun x ^ 2 / (u x + ε) ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 ∂volume ≤
        ∫ x in Ω, η.toFun x ^ 2 / (u x + ε) ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 ∂volume := by
    exact MeasureTheory.setIntegral_mono_set hweight_int
      (ae_of_all _ (by intro x; positivity))
      (ae_of_all _ (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
        )
  have hgrad_sq_bound :
      ∫ x in Bhalf, ‖hw_v_half.weakGrad x‖ ^ 2 ∂volume ≤
        4 * A.1.Λ * ∫ x in Ω, ‖fderiv ℝ η.toFun x‖ ^ 2 ∂volume := by
    have hlog' :
        ∫ x in Ω, η.toFun x ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 / (u x + ε) ^ 2 ∂volume ≤
          4 * A.1.Λ * ∫ x in Ω, ‖fderiv ℝ η.toFun x‖ ^ 2 ∂volume := by
      simpa [A.lam_eq_one] using hlog
    have hlog'' :
        ∫ x in Ω, η.toFun x ^ 2 / (u x + ε) ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 ∂volume ≤
          4 * A.1.Λ * ∫ x in Ω, ‖fderiv ℝ η.toFun x‖ ^ 2 ∂volume := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hlog'
    rw [hhalf_eq]
    exact le_trans hhalf_le hlog''
  have hderiv_sq_int :
      IntegrableOn (fun x => ‖fderiv ℝ η.toFun x‖ ^ 2) Ω volume := by
    have hmeas : AEStronglyMeasurable (fun x => ‖fderiv ℝ η.toFun x‖ ^ 2) volume := by
      have hmeas' : Measurable (fun x => ‖fderiv ℝ η.toFun x‖ ^ 2) := by
        fun_prop
      exact hmeas'.aestronglyMeasurable
    have hbd :
        ∀ᵐ x ∂(volume.restrict Ω), ‖‖fderiv ℝ η.toFun x‖ ^ 2‖ ≤ (4 * (Mst : ℝ)) ^ 2 := by
      filter_upwards with x
      have hgrad_bd :
          ‖fderiv ℝ η.toFun x‖ ≤ (Mst : ℝ) * (((3 / 4 : ℝ) - 1 / 2)⁻¹) := by
        simpa using η.grad_bound x
      have hgrad_bd' : ‖fderiv ℝ η.toFun x‖ ≤ 4 * (Mst : ℝ) := by
        have hgrad_bd'' : ‖fderiv ℝ η.toFun x‖ ≤ (Mst : ℝ) * 4 := by
          calc
            ‖fderiv ℝ η.toFun x‖ ≤ (Mst : ℝ) * (((3 / 4 : ℝ) - 1 / 2)⁻¹) := hgrad_bd
            _ = (Mst : ℝ) * 4 := by norm_num
        simpa [mul_comm] using hgrad_bd''
      have hsq_nonneg : 0 ≤ ‖fderiv ℝ η.toFun x‖ ^ 2 := by positivity
      have hsq : ‖fderiv ℝ η.toFun x‖ ^ 2 ≤ (4 * (Mst : ℝ)) ^ 2 := by
        nlinarith [hgrad_bd', norm_nonneg (fderiv ℝ η.toFun x)]
      rw [Real.norm_of_nonneg hsq_nonneg]
      exact hsq
    exact Measure.integrableOn_of_bounded
      (s_finite := by simpa [Ω] using measure_ball_lt_top.ne)
      hmeas hbd
  have hderiv_sq_bound :
      ∫ x in Ω, ‖fderiv ℝ η.toFun x‖ ^ 2 ∂volume ≤
        (4 * (Mst : ℝ)) ^ 2 * volume.real Ω := by
    have hmono := MeasureTheory.setIntegral_mono (μ := volume) (s := Ω)
      (f := fun x => ‖fderiv ℝ η.toFun x‖ ^ 2)
      (g := fun _ : E => (4 * (Mst : ℝ)) ^ 2)
      hderiv_sq_int (integrableOn_const (μ := volume) (show volume Ω ≠ ∞ by simpa [Ω] using measure_ball_lt_top.ne))
      (by
        intro x
        have hgrad_bd :
            ‖fderiv ℝ η.toFun x‖ ≤ (Mst : ℝ) * (((3 / 4 : ℝ) - 1 / 2)⁻¹) := by
          simpa using η.grad_bound x
        have hbd' : ‖fderiv ℝ η.toFun x‖ ≤ 4 * (Mst : ℝ) := by
          have hbd'' : ‖fderiv ℝ η.toFun x‖ ≤ (Mst : ℝ) * 4 := by
            calc
              ‖fderiv ℝ η.toFun x‖ ≤ (Mst : ℝ) * (((3 / 4 : ℝ) - 1 / 2)⁻¹) := hgrad_bd
              _ = (Mst : ℝ) * 4 := by norm_num
          simpa [mul_comm] using hbd''
        have hsq : ‖fderiv ℝ η.toFun x‖ ^ 2 ≤ (4 * (Mst : ℝ)) ^ 2 := by
          nlinarith [hbd', norm_nonneg (fderiv ℝ η.toFun x)]
        exact hsq)
    simpa [Ω, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
      using hmono
  have hgrad_lp_eq :
      MeasureTheory.lpNorm (fun x => ‖hw_v_half.weakGrad x‖) 2 (volume.restrict Bhalf) =
        (∫ x in Bhalf, ‖hw_v_half.weakGrad x‖ ^ 2 ∂volume) ^ ((1 : ℝ) / 2) := by
    simpa using
      (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
        (μ := volume.restrict Bhalf) (p := (2 : ℝ≥0∞))
        (f := fun x => ‖hw_v_half.weakGrad x‖) (by norm_num) (by norm_num)
        hw_v_half.weakGrad_norm_memLp.aestronglyMeasurable)
  have hgrad_lp_bound :
      MeasureTheory.lpNorm (fun x => ‖hw_v_half.weakGrad x‖) 2 (volume.restrict Bhalf) ≤
        8 * (Mst : ℝ) * A.1.Λ ^ ((1 : ℝ) / 2) * (volume.real Ω) ^ ((1 : ℝ) / 2) := by
    rw [hgrad_lp_eq]
    have hgrad_sq_bound' :
        ∫ x in Bhalf, ‖hw_v_half.weakGrad x‖ ^ 2 ∂volume ≤
          4 * A.1.Λ * ((4 * (Mst : ℝ)) ^ 2 * volume.real Ω) := by
      calc
        ∫ x in Bhalf, ‖hw_v_half.weakGrad x‖ ^ 2 ∂volume
            ≤ 4 * A.1.Λ * ∫ x in Ω, ‖fderiv ℝ η.toFun x‖ ^ 2 ∂volume := hgrad_sq_bound
        _ ≤ 4 * A.1.Λ * ((4 * (Mst : ℝ)) ^ 2 * volume.real Ω) := by
              exact mul_le_mul_of_nonneg_left hderiv_sq_bound (by nlinarith [A.1.Λ_nonneg])
    have hmain :
        (∫ x in Bhalf, ‖hw_v_half.weakGrad x‖ ^ 2 ∂volume) ^
            ((1 : ℝ) / 2) ≤
          (4 * A.1.Λ * ((4 * (Mst : ℝ)) ^ 2 * volume.real Ω)) ^ ((1 : ℝ) / 2) := by
      exact Real.rpow_le_rpow (by positivity) hgrad_sq_bound' (by norm_num)
    refine le_trans hmain ?_
    have hcalc :
        (4 * A.1.Λ * ((4 * (Mst : ℝ)) ^ 2 * volume.real Ω)) ^ ((1 : ℝ) / 2) =
          8 * (Mst : ℝ) * A.1.Λ ^ ((1 : ℝ) / 2) * (volume.real Ω) ^ ((1 : ℝ) / 2) := by
      have hsqrt4 :
          (4 * A.1.Λ) ^ ((1 : ℝ) / 2) = 2 * A.1.Λ ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (4 : ℝ)) A.1.Λ_nonneg]
        norm_num [Real.sqrt_eq_rpow]
      rw [show 4 * A.1.Λ * ((4 * (Mst : ℝ)) ^ 2 * volume.real Ω) =
            (4 * A.1.Λ) * ((4 * (Mst : ℝ)) ^ 2 * volume.real Ω) by ring,
        Real.mul_rpow (by nlinarith [A.1.Λ_nonneg] : 0 ≤ 4 * A.1.Λ)
          (by positivity : 0 ≤ (4 * (Mst : ℝ)) ^ 2 * volume.real Ω),
        Real.mul_rpow (by positivity : 0 ≤ (4 * (Mst : ℝ)) ^ 2)
          (by positivity : 0 ≤ volume.real Ω),
        show ((4 * (Mst : ℝ)) ^ 2) ^ ((1 : ℝ) / 2) = 4 * (Mst : ℝ) by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq]
          positivity,
        hsqrt4]
      ring
    rw [hcalc]
  calc
    (⨍ x in Bhalf, |v x - ⨍ y in Bhalf, v y ∂volume| ∂volume)
        ≤ Cmo * (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) *
            MeasureTheory.lpNorm (fun x => ‖hw_v_half.weakGrad x‖) 2
              (volume.restrict Bhalf) := by
            simpa [Bhalf, hw_v_half] using
              (crossover_average_abs_sub_average_ball_le_grad_lpNorm_two
                (u := v) (x₀ := (0 : E)) (R := (1 / 2 : ℝ))
                (by norm_num) hw_v_half)
    _ ≤ Cmo * (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) *
          (8 * (Mst : ℝ) * A.1.Λ ^ ((1 : ℝ) / 2) * (volume.real Ω) ^ ((1 : ℝ) / 2)) := by
            have hfac_nonneg : 0 ≤ Cmo * (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
              have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
              rw [show Cmo =
                (volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d by rfl]
              exact mul_nonneg
                (mul_nonneg
                  (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _)
                  (C_poinc_val_pos hd_pos).le)
                (Real.rpow_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ)) _)
            exact mul_le_mul_of_nonneg_left hgrad_lp_bound hfac_nonneg
    _ = c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by
          change
            (((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) *
              (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) *
              (8 * (Mst : ℝ) * A.1.Λ ^ ((1 : ℝ) / 2) *
                (volume.real (Metric.ball (0 : E) 1)) ^ ((1 : ℝ) / 2))) =
              c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)
          simp [c_crossover_bmo_scale, mul_assoc, mul_left_comm, mul_comm]
end DeGiorgi
