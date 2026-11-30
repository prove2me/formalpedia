-- Prove2me | solution 1 for Kyprianou.Ch05.predictableRectangleCountFactorisationGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:27:58.1508+00:00
-- url     : https://prove2.me/submissions/1da67a70-21a2-43de-965a-4551931ff0d9

import Theorems.hex_c4.hex_4f.Thm_Kyprianou_Ch05_prmCountFirstMomentENNRealV1GenericV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson
open Kyprianou.Ch05

/-- Generic mark-space extension: predictableRectangleCountFactorisation. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hFuture : ∀ (u v : NNReal) (B : Set E),
      u ≤ v → MeasurableSet B →
      ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (fun w => N.N w (Set.Ioc (u : Real) (v : Real) ×ˢ B))
          inferInstance) (F u) P) :
    ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A := by
  intro u v B A huv hB hA
  let f : Omega → ENNReal := fun omega =>
    N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B)
  have hS : MeasurableSet (Set.Ioc (u : Real) (v : Real) ×ˢ B) :=
    measurableSet_Ioc.prod hB
  have hf : Measurable f := N.measurable_eval hS
  have hf' : Measurable[MeasurableSpace.comap f inferInstance] f :=
    comap_measurable f
  have hg : Measurable[F u] (A.indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator hA
  have hi := hFuture u v B huv hB
  change (∫⁻ omega, f omega * A.indicator (fun _ => (1 : ENNReal)) omega ∂P) = _
  rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    hf.comap_le (F.le u) hi hf' hg]
  have hIndicator :
      (∫⁻ omega, A.indicator (fun _ => (1 : ENNReal)) omega ∂P) = P A := by
    exact lintegral_indicator_one (F.le u _ hA)
  rw [prmCountFirstMomentENNRealV1GenericV1 P levyMeasure N _ hS, hIndicator]
