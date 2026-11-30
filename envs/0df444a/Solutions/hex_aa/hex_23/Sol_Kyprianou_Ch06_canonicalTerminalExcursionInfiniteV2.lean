-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalTerminalExcursionInfiniteV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:53:27.196002+00:00
-- url     : https://prove2.me/submissions/6b1bd7ad-4245-420e-ac2c-2a06a1d8cb82

import Theorems.hex_5f.hex_bf.Thm_Kyprianou_Ch06_finiteTotalLocalTimeAttainedV2
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Theorems.hex_aa.hex_f8.Thm_Kyprianou_Ch06_Bridges_terminalExcursionInfiniteOfAttainedClockCeilingV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Infinite terminal mark when local time is finite. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∀ᵐ omega ∂P, totalLocalTimeV2 L omega ≠ ⊤ →
      ∃ m : ExcursionMarkV2, terminalExcursionV2 X L omega = some m ∧
        excursionLifetimeV2 m = ⊤ := by
  have ha := finiteTotalLocalTimeAttainedV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  have hv := canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  filter_upwards [ha, hv] with w hw hvw
  intro hfin
  obtain ⟨T, hT⟩ := hw hfin
  exact Bridges.terminalExcursionInfiniteOfAttainedClockCeilingV2 X L w T hT hvw
