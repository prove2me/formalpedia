-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSNModelCompletionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:04:36.839212+00:00
-- url     : https://prove2.me/submissions/6431fbb9-b7ab-46db-9a14-4913ca3e1162

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) :
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∃ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X ∧ Dc.triplet = D.triplet ∧ Dc.gaussianCoefficient = D.gaussianCoefficient := by
  let Ωc := NullMeasurableSpace Ω P
  let Pc := P.completion
  letI : IsProbabilityMeasure Pc := ⟨by change P Set.univ = 1; exact measure_univ⟩
  have hz (w : Ω) : D.X 0 w = 0 := congrFun D.levy.start_zero w
  have hAEm (t : ℝ≥0) : AEMeasurable (D.X t) P := by
    have hh := (D.levy.stationary_increments (0 : ℝ≥0) t).aemeasurable_fst
    rw [zero_add] at hh
    change AEMeasurable (fun w => D.X t w - D.X 0 w) P at hh
    simpa only [hz, sub_zero] using hh
  have hInc (s t : ℝ≥0) : AEMeasurable (increment D.X s t) P :=
    (hAEm t).sub (hAEm s)
  have hIncPc (s t : ℝ≥0) : @Measurable Ωc ℝ _ _ (increment D.X s t) := (hInc s t).nullMeasurable
  have hMap (f : Ω → ℝ) (hf : AEMeasurable f P) :
      @Measure.map Ωc ℝ _ _ f Pc = Measure.map f P := by
    ext B hB
    exact (Measure.map_apply hf.nullMeasurable hB).trans
      (Measure.map_apply_of_aemeasurable hf hB).symm
  have hLevy : IsLevyProcess (Ω := Ωc) D.X Pc := by
    refine ⟨D.levy.start_zero, ?_, ?_, D.levy.cadlag_ae⟩
    · intro n t ht
      apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro B S hS
      exact (D.levy.indep_increments n t ht).measure_inter_preimage_eq_mul B hS
    · intro s t
      have h := D.levy.stationary_increments s t
      refine ⟨Measurable.aemeasurable (hIncPc s (s+t)), Measurable.aemeasurable (hIncPc 0 t), ?_⟩
      exact (hMap (increment D.X s (s+t)) (hInc s (s+t))).trans
        (h.map_eq.trans (hMap (increment D.X 0 t) (hInc 0 t)).symm)
  let Dc : SpectrallyNegativeModel Ωc Pc :=
    { X := D.X
      levy := hLevy
      triplet := D.triplet
      characteristic := by
        intro t ξ
        exact (congrArg (fun μ : Measure ℝ => charFun μ ξ) (hMap (D.X t) (hAEm t))).trans
          (D.characteristic t ξ)
      negativeJumps := D.negativeJumps
      gaussianCoefficient := D.gaussianCoefficient
      gaussianNonnegative := D.gaussianNonnegative
      gaussianVarianceMatch := D.gaussianVarianceMatch
      excludesNegativeSubordinator := D.excludesNegativeSubordinator }
  exact ⟨Dc, rfl, rfl, rfl⟩
