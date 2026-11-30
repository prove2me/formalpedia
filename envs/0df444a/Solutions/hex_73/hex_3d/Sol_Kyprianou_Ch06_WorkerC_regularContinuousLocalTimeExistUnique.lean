-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.regularContinuousLocalTimeExistUnique
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:56:18.596312+00:00
-- url     : https://prove2.me/submissions/a24ad333-fa34-409e-a9ae-43a077e59c80
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ab.hex_fa.Thm_Kyprianou_Ch06_WorkerC_regularMaximumClockExistence
import Theorems.hex_4a.hex_36.Thm_Kyprianou_Ch06_WorkerC_continuousMaximumClockUniqueness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsRegularFor P X 0 (Set.Ici 0) →
    (∃ L : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X L ∧
      ∀ L' : NNReal → Omega → NNReal,
        IsContinuousLocalTimeAtMaximum P F X L' →
        ∃ c : Real, 0 < c ∧
          ∀ᵐ omega ∂P, ∀ t : NNReal,
            (L' t omega : Real) = c * (L t omega : Real)) := by
  intro hr
  obtain ⟨L, hL⟩ := Kyprianou.Ch06.WorkerC.regularMaximumClockExistence
    P F X hX hF hComplete hAdapted hIndependentOfPast hr
  exact ⟨L, hL, fun L' hL' => Kyprianou.Ch06.WorkerC.continuousMaximumClockUniqueness
    P F X hX hF hComplete hAdapted hIndependentOfPast hr L L' hL hL'⟩
