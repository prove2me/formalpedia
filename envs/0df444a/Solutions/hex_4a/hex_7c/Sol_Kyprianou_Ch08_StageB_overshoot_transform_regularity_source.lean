-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.overshoot_transform_regularity_source
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:57:02.799014+00:00
-- url     : https://prove2.me/submissions/a276b7f7-10ed-48ce-b695-bc0683c3429d

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_d0.hex_8c.Thm_Kyprianou_Ch08_StageB_positive_moment_laplace_completion
import Theorems.hex_a7.hex_74.Thm_Kyprianou_Ch08_StageB_overshoot_transform_regularity_complete
import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (x : ℝ) :
    let L (p c : ℝ) := ∫ w, downEsscherPayoff D.X p c x w ∂P
    (∀ p ≥ 0, AnalyticOnNhd ℝ (L p) (Ioi 0) ∧ ContinuousOn (L p) (Ici 0)) ∧
    (∀ c ≥ 0, ContinuousOn (fun p => L p c) (Ici 0)) := by
  intro L
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1
    exact measure_univ⟩
  obtain ⟨Dc,hX,_,_⟩ := sourceSNModelCompletionV1 Ω P D
  let M (p c : ℝ) := ∫ w, downEsscherPayoff Dc.X p c x w ∂P.completion
  have hVc := positive_moment_laplace_completion Ω P D ψ hψ Dc hX
  obtain ⟨hI,hT,hD⟩ := overshoot_transform_regularity_complete (NullMeasurableSpace Ω P) P.completion
    Dc ψ hVc x
  have he (p c : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) : M p c = L p c := by
    have hh := hI p c hp hc
    rw [hX] at hh
    unfold M L
    rw [hX]
    exact (realIntegralDescendsFromCompletionV1 P _ hh).2
  refine ⟨fun p hp => ⟨?_,?_⟩, fun c hc => ?_⟩
  · exact (hT p hp).1.congr isOpen_Ioi (fun c hc => he p c hp (le_of_lt hc))
  · exact (hT p hp).2.congr (fun c hc => (he p c hp hc).symm)
  · exact (hD c hc).congr (fun p hp => (he p c hp hc).symm)
