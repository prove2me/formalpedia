-- Prove2me | solution 1 for rogozinProductMeasurePositiveKernelIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:02:40.413454+00:00
-- url     : https://prove2.me/submissions/130492d6-15e7-40fb-9662-d143c7ca7580

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {T : Type} [MeasurableSpace T]
    (M : Measure ℝ) [IsFiniteMeasure M] (N : Measure T) [IsProbabilityMeasure N]
    (A : Set (ℝ × T)) (hA : MeasurableSet A)
    (x : ℝ) (k : ℝ → ℝ)
    (hK : ∀ i : ℝ, N ((fun f : T => (i,f)) ⁻¹' A) =
      if x < i then ENNReal.ofReal (k (i-x)) else 0)
    (hNonneg : ∀ z : ℝ, 0 < z → 0 ≤ k z) :
    ((M.prod N) A).toReal = ∫ z in Ioi 0, k z ∂(M.map (fun i => i-x)) := by
  let g (i : ℝ) := N ((fun f : T => (i,f)) ⁻¹' A)
  have hg : Measurable g := measurable_measure_prodMk_left hA
  have hT : Measurable (fun i : ℝ => i-x) := measurable_id.sub_const x
  have hE (i : ℝ) : (g i).toReal = (Ioi (0:ℝ)).indicator k (i-x) := by
    unfold g
    rw [hK]
    by_cases h : x < i
    · have hI : i-x ∈ Ioi (0:ℝ) := sub_pos.mpr h
      rw [if_pos h, ENNReal.toReal_ofReal (hNonneg _ hI),indicator_of_mem hI]
    · have hI : i-x ∉ Ioi (0:ℝ) := by simpa only [mem_Ioi,sub_pos] using h
      rw [if_neg h,ENNReal.toReal_zero,indicator_of_notMem hI]
  have hG : Measurable ((Ioi (0:ℝ)).indicator k) := by
    have h' : (Ioi (0:ℝ)).indicator k = fun z => (g (z+x)).toReal := by
      funext z
      rw [hE,add_sub_cancel_right]
    rw [h']
    exact hg.ennreal_toReal.comp (measurable_id.add_const x)
  rw [Measure.prod_apply hA, ← integral_indicator measurableSet_Ioi,
    integral_map hT.aemeasurable hG.aestronglyMeasurable]
  change (∫⁻ i, g i ∂M).toReal = _
  have he : ∀ᵐ i ∂M, 0 ≤ (g i).toReal :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  rw [← integral_congr_ae (Filter.Eventually.of_forall hE),
    integral_eq_lintegral_of_nonneg_ae he hg.ennreal_toReal.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro i
  rw [ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := N)))
