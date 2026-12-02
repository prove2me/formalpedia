-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularContactsRecursionWithShortGapsStrongV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T06:45:50.437752+00:00
-- url     : https://prove2.me/submissions/a15adb82-fa8e-411b-bf6e-7b9797ba4525
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Parent bridge: 74ebf from stopping-only (Proved) + bound-only (Open).
-- Imports own Proved submission to avoid stranded and connect to mission graph.
-- Split file (~70 lines, >5, <250).
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_00.hex_da.Thm_Kyprianou_Ch06_WorkerC_irregularContactsStoppingOnlyV1
import Theorems.hex_d9.hex_8d.Thm_Kyprianou_Ch06_WorkerC_irregularContactsShortGapBoundStrongV1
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
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    ∃ (T : Nat → Omega → WithTop NNReal) (d : NNReal) (p : ENNReal), 0 < d ∧ p < 1 ∧ (∀ w : Omega, T 0 w = 0) ∧ (∀ (n : Nat) (w : Omega), T (n + 1) w = sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | T n w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) ∧ (∀ w : Omega, Monotone (fun n => T n w)) ∧ (∀ n : Nat, IsStopTime F (T n)) ∧ (∀ (n : Nat) (B : Set Omega), (∀ (t : NNReal), @MeasurableSet Omega (F t) (B ∩ {w | T n w ≤ (t : WithTop NNReal)})) → P {w | w ∈ B ∧ T (n + 1) w ≠ ⊤ ∧ T (n + 1) w ≤ T n w + (d : WithTop NNReal)} ≤ p * P {w | w ∈ B ∧ T n w ≠ ⊤}) := by
  classical
  obtain ⟨T, hT0, hTsucc, hMono, hStop⟩ :=
    Kyprianou.Ch06.WorkerC.irregularContactsStoppingOnlyV1 P F X hX hF hComplete hAdapted hIndependentOfPast hirreg
  obtain ⟨d, p, hdpos, hp_lt, hStep⟩ :=
    Kyprianou.Ch06.WorkerC.irregularContactsShortGapBoundStrongV1 P F X hX hF hComplete hAdapted hIndependentOfPast hirreg T hT0 hTsucc hMono hStop
  exact ⟨T, d, p, hdpos, hp_lt, hT0, hTsucc, hMono, hStop, hStep⟩
