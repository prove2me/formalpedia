-- Prove2me | solution 1 for cramerTiltedResolventsFromScalarSurvivingKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:46:37.593469+00:00
-- url     : https://prove2.me/submissions/8746e97a-7ae1-4eab-96ee-83a4b6b8c415

import Mathlib
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (K : ℝ → Measure ℝ) (hK : Measurable K)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ t in Ici (0:ℝ), K t B ∂volume)
    (ν : ℝ) (κ : ℝ → ℝ) (hRoot : κ (-ν) = 0)
    (hκ : ∀ h : ℝ, 0 < h → 0 < κ (-ν+h))
    (hSupp : ∀ t : ℝ, 0 ≤ t → K t (Iio 0) = 0)
    (hL : ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ, -ν ≤ θ →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂K t) =
        ENNReal.ofReal (Real.exp (-t*κ θ))) :
    ∃ A : Measure ℝ, IsProbabilityMeasure A ∧ A (Iio 0) = 0 ∧
      ∀ h : ℝ, 0 < h →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y)) ∂A) = (ENNReal.ofReal (1 + κ (-ν+h)))⁻¹ ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y))
          ∂(U.withDensity (fun y => ENNReal.ofReal (Real.exp (ν*y))))) =
          (ENNReal.ofReal (κ (-ν+h)))⁻¹ := by
  let W := volume.restrict (Ici (0:ℝ))
  let F (a y : ℝ) := ENNReal.ofReal (Real.exp (a*y))
  let K' (t : ℝ) := (K t).withDensity (F ν)
  let G (t : ℝ) := F (-1) t • K' t
  let A := W.bind G
  have hF (a : ℝ) : Measurable (F a) := by unfold F; fun_prop
  have hK' : Measurable K' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hB' : Measurable (B.indicator (F ν)) := (hF ν).indicator hB
    simpa only [Function.comp_def,K',withDensity_apply _ hB,lintegral_indicator hB] using
      (Measure.measurable_lintegral hB').comp hK
  have hG : Measurable G := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simpa only [G,Measure.smul_apply,smul_eq_mul,Function.comp_def] using
      (hF (-1)).fun_mul ((Measure.measurable_coe hB).comp hK')
  have hFB (h y : ℝ) : F ν y * F (-h) y = F (-(-ν+h)) y := by
    unfold F
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  have hE (c : ℝ) (hc : 0 < c) :
      (∫⁻ t, F (-c) t ∂W) = (ENNReal.ofReal c)⁻¹ := by
    have hi : Integrable (fun t : ℝ => Real.exp (-c*t)) W :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0)
    change (∫⁻ t, ENNReal.ofReal (Real.exp (-c*t)) ∂W) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => Real.exp_nonneg _)),
      show W = volume.restrict (Ici 0) from rfl,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_neg_of_pos hc),mul_zero,Real.exp_zero,neg_div_neg_eq,
      one_div,ENNReal.ofReal_inv_of_pos hc]
  have hA (h : ℝ) (hh : 0 ≤ h) (hp : 0 < 1+κ (-ν+h)) :
      (∫⁻ y, F (-h) y ∂A) = (ENNReal.ofReal (1+κ (-ν+h)))⁻¹ := by
    rw [show A = W.bind G from rfl,Measure.lintegral_bind hG.aemeasurable (hF (-h)).aemeasurable]
    rw [← hE _ hp]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici (μ := volume)] with t ht
    rw [show G t = F (-1) t • (K t).withDensity (F ν) from rfl,lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ (hF ν) (hF (-h))]
    simp_rw [Pi.mul_apply,hFB]
    rw [hL t ht (-ν+h) (le_add_of_nonneg_right hh),smul_eq_mul]
    unfold F
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  have hMass := hA 0 le_rfl (by rw [add_zero,hRoot,add_zero]; norm_num)
  have hProb : IsProbabilityMeasure A := by
    constructor
    simpa only [F,neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,lintegral_one,add_zero,hRoot,inv_one] using hMass
  have hAs : A (Iio 0) = 0 := by
    rw [show A = W.bind G from rfl, Measure.bind_apply measurableSet_Iio hG.aemeasurable]
    have h : (fun t => G t (Iio 0)) =ᵐ[W] fun _ => 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ici (μ := volume)] with t ht
      rw [show G t = F (-1) t • (K t).withDensity (F ν) from rfl,
        Measure.smul_apply,withDensity_apply _ measurableSet_Iio,Measure.restrict_eq_zero.mpr (hSupp t ht)]
      simp
    rw [lintegral_congr_ae h,lintegral_zero]
  have hU' : U = W.bind K := by
    apply Measure.ext
    intro B hB
    rw [hU B hB,Measure.bind_apply hB hK.aemeasurable]
  refine ⟨A,hProb,hAs,fun h hh => ⟨hA h hh.le (by linarith [hκ _ hh]),?_⟩⟩
  rw [lintegral_withDensity_eq_lintegral_mul _ (hF ν) (hF (-h)),hU']
  simp_rw [Pi.mul_apply,hFB]
  rw [Measure.lintegral_bind hK.aemeasurable (hF (-(-ν+h))).aemeasurable,← hE _ (hκ _ hh)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici (μ := volume)] with t ht
  rw [hL t ht (-ν+h) (le_add_of_nonneg_right hh.le)]
  congr 2
  ring
