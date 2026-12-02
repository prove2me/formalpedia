-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionPriorTailCondIndepV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T14:22:08.587937+00:00
-- url     : https://prove2.me/submissions/3a0ae54c-ab34-4326-b08e-4df03071f6d2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_86.hex_7e.Thm_localTimeRegularOrIrregularCase
import Theorems.hex_bf.hex_78.Thm_Kyprianou_Ch06_Bridges_priorTailCoverMeasDisjointExcursionV2
import Theorems.hex_ab.hex_ce.Thm_Kyprianou_Ch06_Bridges_regularClockPriorTailCondIndepV2
import Theorems.hex_1c.hex_03.Thm_Kyprianou_Ch06_Bridges_markedClockPriorTailCondIndepV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i}) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let prior (s : NNReal) (w : Omega) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) := (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
    forall (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A -> MeasurableSet B -> P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A /\ tail s w ∈ B} * P {w | (s : WithTop NNReal) < life w} = P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A} * P {w | (s : WithTop NNReal) < life w /\ tail s w ∈ B}  := by
  dsimp only
  intro s A B hA hB
  rcases localTimeRegularOrIrregularCase P X hX with hRegular | hIrregular
  · apply Kyprianou.Ch06.Bridges.regularClockPriorTailCondIndepV2
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast
      (hLocal.2.2.2.2.2.2.1 hRegular) s A B hA hB
    exact Kyprianou.Ch06.Bridges.priorTailCoverMeasDisjointExcursionV2 s
  · apply Kyprianou.Ch06.Bridges.markedClockPriorTailCondIndepV2
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast
      (hLocal.2.2.2.2.2.2.2 hIrregular) s A B hA hB
    exact Kyprianou.Ch06.Bridges.priorTailCoverMeasDisjointExcursionV2 s
