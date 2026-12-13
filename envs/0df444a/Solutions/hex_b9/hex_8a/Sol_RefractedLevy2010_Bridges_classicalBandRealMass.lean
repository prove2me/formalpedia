-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalBandRealMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:15:50.090959+00:00
-- url     : https://prove2.me/submissions/fab84d0d-ee19-4265-9b5b-bd902082c1b0

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) (B : Set ℝ) (hB : MeasurableSet B) :
    let D := B ∩ Icc 0 a
    (∫⁻ y in B, ENNReal.ofReal (baseDensity W a x y)) =
      ENNReal.ofReal ((W x/W a)*(∫ y in D,W (a-y)) - ∫ y in D,W (x-y)) ∧
    0 ≤ (W x/W a)*(∫ y in D,W (a-y)) - ∫ y in D,W (x-y) := by
  intro D
  let f (y : ℝ) := W x/W a*W (a-y)-W (x-y)
  have hWa := Bridges.scalePositiveOnInterior X hX q hq W hW a ha
  obtain ⟨hm,hMon,hN⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  have hIco (z : ℝ) (hz : z ≤ a) : IntegrableOn (fun y => W (z-y)) D := by
    haveI : IsFiniteMeasure (volume.restrict D) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top⟩
    refine (integrable_const (W a)).mono' ((hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (hB.inter measurableSet_Icc) (μ := volume)] with y hy
    have hya : z-y ≤ a := (sub_le_self _ hy.2.1).trans hz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hN _)] using hMon hya
  have hfi : IntegrableOn f D := ((hIco a le_rfl).const_mul _).sub (hIco x hx.2)
  have hf : ∀ᵐ y ∂(volume.restrict D), 0 ≤ f y := by
    have H := (Bridges.classicalBandDensity X hX q hq W hW a ha x hx).2.1
    have H' : ∀ᵐ y ∂(volume.restrict D), 0 ≤ baseDensity W a x y :=
      ae_mono Measure.restrict_le_self H
    filter_upwards [H',ae_restrict_mem (hB.inter measurableSet_Icc) (μ := volume)] with y hy hmem
    simp only [baseDensity,if_pos (show (0 : ℝ) ≤ y ∧ y ≤ a from hmem.2)] at hy
    change 0 ≤ W x/W a*W (a-y)-W (x-y)
    convert hy using 1 <;> ring
  have hd : (∫⁻ y in B, ENNReal.ofReal (baseDensity W a x y)) =
      ∫⁻ y in D, ENNReal.ofReal (f y) := by
    have hEq : (fun y => ENNReal.ofReal (baseDensity W a x y)) =
        (Icc 0 a).indicator (fun y => ENNReal.ofReal (f y)) := by
      funext y
      by_cases hy : y ∈ Icc (0 : ℝ) a
      · rw [indicator_of_mem hy]
        simp only [baseDensity,if_pos (show (0 : ℝ) ≤ y ∧ y ≤ a from hy),f]
        congr 1
        ring
      · rw [indicator_of_notMem hy]
        have hh : ¬ (0 ≤ y ∧ y ≤ a) := hy
        simp [baseDensity,hh]
    rw [hEq,lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
    rw [inter_comm (Icc 0 a) B]
  have hInt : (∫ y in D,f y) = (W x/W a)*(∫ y in D,W (a-y)) - ∫ y in D,W (x-y) := by
    unfold f
    rw [integral_sub ((hIco a le_rfl).const_mul _) (hIco x hx.2),integral_const_mul]
  constructor
  · rw [hd,← ofReal_integral_eq_lintegral_ofReal hfi hf,hInt]
  · rw [← hInt]
    exact integral_nonneg_of_ae hf
