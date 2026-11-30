-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalIndexedExcursionDataValidV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:16:51.040757+00:00
-- url     : https://prove2.me/submissions/a22c7823-bb08-489f-8bb5-9815ca23ff94

import Theorems.hex_4a.hex_85.Thm_Kyprianou_Ch06_Bridges_indexedExcursionDataLifetimePositiveV2
import Theorems.hex_58.hex_ca.Thm_Kyprianou_Ch06_Bridges_indexedExcursionDepthTerminalShapeV2
import Theorems.hex_b5.hex_d0.Thm_Kyprianou_Ch06_canonicalIndexedExcursionInteriorNegativeV2
import Theorems.hex_1c.hex_35.Thm_Kyprianou_Ch06_canonicalIndexedExcursionPathCadlagV2
import Theorems.hex_1a.hex_b2.Thm_Kyprianou_Ch06_canonicalIndexedExcursionTerminalNonnegativeV2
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

/-- Validity of every indexed excursion datum. -/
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
    ∀ᵐ omega ∂P, ∀ s : NNReal, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L s omega = some z → ValidExcursionMarkV2 z := by
  have hi := canonicalIndexedExcursionInteriorNegativeV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  have hc := canonicalIndexedExcursionPathCadlagV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  have hn := canonicalIndexedExcursionTerminalNonnegativeV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  filter_upwards [hi, hc, hn] with w hiw hcw hnw
  intro s z hz
  have hpos := Bridges.indexedExcursionDataLifetimePositiveV2 X L s w z hz
  have hd := Bridges.indexedExcursionDepthTerminalShapeV2 X L s w z hz (hnw s z hz)
  exact ⟨hpos, hiw s z hz, (hcw s z hz).1, (hcw s z hz).2, hd.1, hd.2⟩
