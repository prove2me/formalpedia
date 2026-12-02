-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionTailMarginalV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T13:33:07.209995+00:00
-- url     : https://prove2.me/submissions/b27f0f12-f6c0-4e57-9b8b-c5a4bea6db7d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_86.hex_7e.Thm_localTimeRegularOrIrregularCase
import Theorems.hex_9c.hex_db.Thm_canonicalExcursionTailMarginalRegularCase
import Theorems.hex_f5.hex_8e.Thm_canonicalExcursionTailMarginalMarkedCase
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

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
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else
        (((life w).untopD 0 - s : NNReal) : WithTop NNReal),
        term w,
        ((config w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1 - s, a.2)))
    ∀ (s : NNReal)
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w} *
          P {w | actual w ∈ B} := by
  rcases localTimeRegularOrIrregularCase P X hX with hRegular | hIrregular
  · exact canonicalExcursionTailMarginalRegularCase
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast hRegular
  · exact canonicalExcursionTailMarginalMarkedCase
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast hIrregular
