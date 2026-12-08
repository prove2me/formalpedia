-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.independent_exp_clock_avoids_path_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:51:09.832479+00:00
-- url     : https://prove2.me/submissions/65ca2880-50e3-4117-a6d7-0f154571b65c

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℝ) (hr : 0 < r)
    (T : Ω → ℝ) (U : Ω → ℝ≥0∞)
    (hT : HasLaw T (expMeasure r) P) (hU : Measurable U)
    (hInd : IndepFun T U P) :
    ∀ᵐ w ∂P, (ENNReal.ofReal (T w)) ≠ U w := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  let A : Set (ℝ × ℝ≥0∞) := {z | ENNReal.ofReal z.1 = z.2}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_fst.ennreal_ofReal measurable_snd
  have hMap : P.map (fun w => (T w,U w)) = (expMeasure r).prod (P.map U) := by
    rw [hInd.map_prod_eq_prod_map_map hT.aemeasurable hU.aemeasurable,hT.map_eq]
  have hμ : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hM : ((expMeasure r).prod (P.map U)) A = 0 := by
    rw [Measure.prod_apply_symm hA]
    have hZ (s : ℝ≥0∞) : (expMeasure r) ((fun x : ℝ => (x,s)) ⁻¹' A) = 0 := by
      by_cases hs : s = ⊤
      · simp [A,hs]
      · have hC : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t = s → t = s.toReal := by
          intro t ht he
          rw [← he,ENNReal.toReal_ofReal ht]
        have hI : ((fun x : ℝ => (x,s)) ⁻¹' A) ⊆ Iio 0 ∪ {s.toReal} := by
          intro t ht
          by_cases h : 0 ≤ t
          · exact Or.inr (mem_singleton_iff.mpr (hC t h ht))
          · exact Or.inl (lt_of_not_ge h)
        have h0 : expMeasure r (Iio (0:ℝ)) = 0 := by
          rw [hμ,withDensity_apply _ measurableSet_Iio]
          refine lintegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
          exact exponentialPDF_of_neg ht
        have h1 : expMeasure r {s.toReal} = 0 := by
          rw [hμ]
          exact (withDensity_absolutelyContinuous _ _) (measure_singleton _)
        exact le_antisymm ((measure_mono hI).trans (by simpa [h0,h1] using
          (measure_union_le (Iio (0:ℝ)) ({s.toReal} : Set ℝ) (μ := expMeasure r)))) bot_le
    simp_rw [hZ,lintegral_zero]
  rw [← hMap,Measure.map_apply_of_aemeasurable (hT.aemeasurable.prodMk hU.aemeasurable) hA] at hM
  exact ae_iff.mpr (by simpa only [A,preimage_setOf_eq,not_not] using hM)
