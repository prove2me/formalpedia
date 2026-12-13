-- Prove2me | solution 1 for RefractedLevy2010.Bridges.integratedLowerBranch
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:52:28.870847+00:00
-- url     : https://prove2.me/submissions/f44d9f91-63aa-45e2-8336-79ec04961e2f

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 850000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q δ b x : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b) (hbx : b ≤ x)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    (∫ y in Icc 0 b,w W V δ b x y) =
      (∫ z in x-b..x,W z) + δ*(∫ z in b..x,V (x-z)*(W z-W (z-b))) := by
  let μ := volume.restrict (Icc (0 : ℝ) b)
  let ν := volume.restrict (Ioc b x)
  let F (z : ℝ × ℝ) := V (x-z.2)*deriv W (z.2-z.1)
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hFm : Measurable F := (hVm.comp (measurable_const.sub measurable_snd)).mul
    ((measurable_deriv W).comp (measurable_snd.sub measurable_fst))
  have hFn (p : ℝ × ℝ) : 0 ≤ F p :=
    mul_nonneg (hVn _) hWmon.deriv_nonneg
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hAct (z : ℝ) (hz : z ∈ Ioc b x) :=
    Bridges.scaleAbsolutelyContinuous X hX q hq W hW (z-b) z
      (sub_nonneg.mpr hz.1.le) (sub_le_self _ hb)
  have hDer (z : ℝ) (hz : z ∈ Ioc b x) :
      IntervalIntegrable (fun y => deriv W (z-y)) volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_self z hb)).1
      (hAct z hz).intervalIntegrable_deriv
    have hi' : IntegrableOn (deriv W) (Ico (z-b) z) :=
      hi.congr_set_ae (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)
    have hM : MeasurePreserving (fun y : ℝ => z-y) volume volume := volume.measurePreserving_sub_left z
    have hMe : MeasurableEmbedding (fun y : ℝ => z-y) := by
      change MeasurableEmbedding (⇑((Homeomorph.neg ℝ).trans (Homeomorph.addLeft z)))
      exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft z)).measurableEmbedding
    have H : (fun y : ℝ => z-y) ⁻¹' Ico (z-b) z = Ioc 0 b := by
      ext y; simp only [mem_preimage,mem_Ico,mem_Ioc]; constructor <;> intro H <;>
        exact ⟨by linarith [H.1,H.2],by linarith [H.1,H.2]⟩
    have hc := (hM.integrableOn_comp_preimage hMe).2 hi'
    rwa [H] at hc
  have hS (z : ℝ) (hz : z ∈ Ioc b x) : (∫ y,F (y,z) ∂μ) = V (x-z)*(W z-W (z-b)) := by
    change (∫ y in Icc (0 : ℝ) b,V (x-z)*deriv W (z-y)) = _
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,integral_const_mul,← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_comp_sub_left,sub_zero,(hAct z hz).integral_deriv_eq_sub]
  have hFi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hFm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 (hDer z hz)
      change Integrable (fun y => V (x-z)*deriv W (z-y)) (volume.restrict (Icc 0 b))
      exact (hi.congr_set_ae Ioc_ae_eq_Icc.symm).const_mul (V (x-z))
    · refine (integrable_const (V x*W x)).mono'
        (hFm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
      have he : (∫ y,‖F (y,z)‖ ∂μ) = ∫ y,F (y,z) ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun y => Real.norm_eq_abs _ |>.trans (abs_of_nonneg (hFn _))))
      rw [he,hS z hz,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hVn _)
        (sub_nonneg.mpr (hWmon (sub_le_self _ hb))))]
      exact mul_le_mul (hVmon (sub_le_self _ (hb.trans hz.1.le)))
        ((sub_le_self _ (hWn _)).trans (hWmon hz.2))
        (sub_nonneg.mpr (hWmon (sub_le_self _ hb))) (hVn x)
  have hW' : Integrable (fun y => W (x-y)) μ := (integrable_const (W x)).mono'
    ((hWm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with y hy
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hWn _)] using hWmon (sub_le_self x hy.1))
  change (∫ y,w W V δ b x y ∂μ) = _
  simp only [w,intervalIntegral.integral_of_le hbx]
  change (∫ y,W (x-y)+δ*(∫ z,F (y,z) ∂ν) ∂μ) = _
  rw [integral_add hW' (hFi.integral_prod_left.const_mul _),integral_const_mul,integral_integral_swap hFi]
  have h1 : (∫ y,W (x-y) ∂μ) = ∫ z in x-b..x,W z := by
    dsimp [μ]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_comp_sub_left,sub_zero]
  have h2 : (∫ z, (∫ y,F (y,z) ∂μ) ∂ν) = ∫ z,V (x-z)*(W z-W (z-b)) ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
    exact hS z hz
  rw [h1,h2]
