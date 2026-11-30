-- Prove2me | solution 1 for Kyprianou.Ch05.predictableClockGeneratorCountsAgreeGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:27:39.346284+00:00
-- url     : https://prove2.me/submissions/8c0577c6-ae4a-4d64-b3e8-1442b1a3f96d

import Theorems.hex_b7.hex_18.Thm_Kyprianou_Ch05_predictableClockInitialCountsAgreeGenericV1
import Theorems.hex_5a.hex_f4.Thm_Kyprianou_Ch05_predictableClockFutureCountsAgreeGenericV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson
open Kyprianou.Ch05

/-- Generic mark-space extension: predictableClockGeneratorCountsAgree. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (D : Set NNReal) (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hGen : (D = {0} ∧ MeasurableSet[F 0] A) ∨
      (∃ i : NNReal, D = Set.Ioi i ∧ MeasurableSet[F i] A)) :
    (∫⁻ w, N.N w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by
  rcases hGen with ⟨rfl, hA⟩ | ⟨i, rfl, hA⟩
  · exact predictableClockInitialCountsAgreeGenericV1 P levyMeasure F N hRect t B hB A C hC hA
  · exact predictableClockFutureCountsAgreeGenericV1 P levyMeasure F N hRect t B hB i A C hC hA
