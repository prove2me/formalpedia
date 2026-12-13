-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedKernelBandShape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:15:33.347158+00:00
-- url     : https://prove2.me/submissions/5cf8fda4-d69c-4aa1-b320-616f63ca8f3a

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_62.hex_af.Thm_RefractedLevy2010_Bridges_scaleDerivativePrimitiveExact

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q δ b x a : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    Measurable (kernel W V δ b x) ∧ Measurable (fun y => w W V δ b x y) ∧
    (∀ y ∈ Icc 0 a, 0 ≤ kernel W V δ b x y ∧
      kernel W V δ b x y ≤ W a + (1+δ*W a)*V a) ∧
    (∀ y ∈ Icc 0 b, x ≤ b → w W V δ b x y = W (x-y)) := by
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hD : Measurable (fun e : ℝ × ℝ => deriv W (e.2-e.1)) :=
    (measurable_deriv W).comp (measurable_snd.sub measurable_fst)
  have hV' : Measurable (fun y : ℝ => V (x-y)) := hVm.comp (measurable_const.sub measurable_id)
  have hA : Measurable (fun y : ℝ => ∫ z in b..x, V (x-z)*deriv W (z-y)) := by
    have hF : Measurable (fun e : ℝ × ℝ => V (x-e.2)*deriv W (e.2-e.1)) :=
      (hV'.comp measurable_snd).mul hD
    by_cases he : b ≤ x
    · simp only [intervalIntegral.integral_of_le he]
      exact hF.stronglyMeasurable.integral_prod_right'.measurable
    · simp only [intervalIntegral.integral_of_ge (le_of_not_ge he)]
      exact hF.stronglyMeasurable.integral_prod_right'.measurable.neg
  have hw : Measurable (fun y => w W V δ b x y) :=
    (hWm.comp (measurable_const.sub measurable_id)).add (measurable_const.mul hA)
  have hk : Measurable (kernel W V δ b x) := hV'.ite measurableSet_Ici hw
  have hReverse (y : ℝ) (hxb : x ≤ b) : w W V δ b x y = W (x-y) := by
    have hZ : (∫ z in Ioc x b,V (x-z)*deriv W (z-y)) = 0 := by
      calc
        _ = ∫ z in Ioc x b, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun z hz => by
          change V (x-z)*deriv W (z-y) = 0
          rw [hV.1 _ (sub_neg.mpr hz.1),zero_mul])
        _ = 0 := by simp
    rw [w,intervalIntegral.integral_of_ge hxb,hZ,neg_zero,mul_zero,add_zero]
  refine ⟨hk,hw,?_,fun y _ hxb => hReverse y hxb⟩
  intro y hy
  have hxy : x-y ≤ a := (sub_le_self _ hy.1).trans hxa
  by_cases hby : b ≤ y
  · rw [kernel,if_pos hby]
    exact ⟨hVn _, (hVmon hxy).trans (by nlinarith [hVn a,hWn a,mul_nonneg hδ (hWn a)])⟩
  · rw [kernel,if_neg hby]
    by_cases hxb : x ≤ b
    · rw [hReverse y hxb]
      exact ⟨hWn _, (hWmon hxy).trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hδ (hWn a))) (hVn a)))⟩
    have hbx : b ≤ x := le_of_not_ge hxb
    have hyb : y ≤ b := (lt_of_not_ge hby).le
    obtain ⟨hi,hprim⟩ := Bridges.scaleDerivativePrimitiveExact X hX q hq W hW (b-y) (x-b)
      (sub_nonneg.mpr hyb) (sub_nonneg.mpr hbx)
    let G (z : ℝ) := deriv W (z-y)
    let F (z : ℝ) := b+z
    have hpre : F ⁻¹' Ioc b x = Ioc 0 (x-b) := by
      ext z; dsimp [F]; simp only [mem_preimage,mem_Ioc]; constructor <;> intro H <;> exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have hmp : MeasurePreserving F volume volume := measurePreserving_add_left volume b
    have hme : MeasurableEmbedding F := (Homeomorph.addLeft b).measurableEmbedding
    have heq : (fun z => G (F z)) = fun z => deriv W (b-y+z) := by
      funext z; dsimp [G,F]; congr 1; ring
    have hgI : IntegrableOn G (Ioc b x) := by
      apply (hmp.integrableOn_comp_preimage hme (s := Ioc b x)).1
      rwa [Function.comp_def,heq,hpre]
    have hgPrim : (∫ z in Ioc b x,G z) = W (x-y)-W (b-y) := by
      rw [← hmp.setIntegral_preimage_emb hme G (Ioc b x),hpre, heq,hprim,
        show b-y+(x-b)=x-y from by ring]
    have hi' : IntegrableOn (fun z => V (x-z)*G z) (Ioc b x) := by
      refine (hgI.const_mul (V a)).mono' ((hV'.mul ((measurable_deriv W).comp
        (measurable_id.sub_const y))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
      have hza : x-z ≤ a := (sub_le_self _ (hb.trans hz.1.le)).trans hxa
      have hg := hWmon.deriv_nonneg (x := z-y)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hVn _) hg)]
      exact mul_le_mul_of_nonneg_right (hVmon hza) hg
    have hJ : (∫ z in Ioc b x,V (x-z)*G z) ≤ V a * W a := by
      calc
        _ ≤ ∫ z in Ioc b x,V a*G z := by
          apply integral_mono_ae hi' (hgI.const_mul _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
          have hz' : x-z ≤ a := (sub_le_self _ (hb.trans hz.1.le)).trans hxa
          exact mul_le_mul_of_nonneg_right (hVmon hz') hWmon.deriv_nonneg
        _ = V a*(W (x-y)-W (b-y)) := by rw [integral_const_mul,hgPrim]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((sub_le_self _ (hWn (b-y))).trans (hWmon hxy)) (hVn a)
    rw [w,intervalIntegral.integral_of_le hbx]
    change 0 ≤ W (x-y)+δ*(∫ z in Ioc b x,V (x-z)*G z) ∧ _
    constructor
    · exact add_nonneg (hWn _) (mul_nonneg hδ (integral_nonneg fun _ =>
        mul_nonneg (hVn _) hWmon.deriv_nonneg))
    · calc
        _ ≤ W a+δ*(V a*W a) := add_le_add (hWmon hxy) (mul_le_mul_of_nonneg_left hJ hδ)
        _ ≤ _ := by nlinarith [hVn a]
