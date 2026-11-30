-- Prove2me | solution 1 for Kyprianou.Ch05.predictableClockInitialCountsAgreeGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:27:38.277101+00:00
-- url     : https://prove2.me/submissions/63f22667-6667-4610-9e0b-e87c306865e0

import Theorems.hex_c4.hex_4f.Thm_Kyprianou_Ch05_prmCountFirstMomentENNRealV1GenericV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson
open Kyprianou.Ch05

/-- Generic mark-space extension: predictableClockInitialCountsAgree. -/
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
    (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hA : MeasurableSet[F 0] A) :
    (∫⁻ w, N.N w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal)) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal)) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by
  classical
  have he : Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal) =
      ({0} : Set Real) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff,
      Real.toNNReal_eq_zero]
    constructor
    · rintro ⟨⟨hs0, _⟩, hsle⟩
      exact le_antisymm hsle hs0
    · rintro rfl
      exact ⟨⟨le_rfl, t.2⟩, le_rfl⟩
  rw [he]
  have hzero : referenceIntensity levyMeasure (({0} : Set Real) ×ˢ (B ∩ C)) = 0 := by
    rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton 0)]
    simp
  rw [hzero]
  simp only [zero_mul, lintegral_zero]
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∫⁻ w, N.N w (({0} : Set Real) ×ˢ (B ∩ C)) ∂P := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ A <;> simp [Set.indicator, hw]
    _ = 0 := (prmCountFirstMomentENNRealV1GenericV1 P levyMeasure N _
      ((measurableSet_singleton 0).prod (hB.inter hC))).trans hzero
