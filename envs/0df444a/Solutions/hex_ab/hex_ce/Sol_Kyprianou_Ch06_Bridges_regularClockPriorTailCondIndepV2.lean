-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regularClockPriorTailCondIndepV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T15:48:35.987799+00:00
-- url     : https://prove2.me/submissions/b6bc46de-0de8-4f09-81b8-e233f5ee9860
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_58.hex_4e.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockContactV2
import Theorems.hex_b5.hex_fd.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifeSurvivalInverseClockIffV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
import Theorems.hex_bf.hex_78.Thm_Kyprianou_Ch06_Bridges_priorTailCoverMeasDisjointExcursionV2
import Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
import Theorems.hex_01.hex_d5.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeTranslationAtAttainedLevelV2
import Theorems.hex_4a.hex_93.Thm_Kyprianou_Ch06_Bridges_canonicalPreterminalConfigurationTranslationV2
import Theorems.hex_cf.hex_e7.Thm_Kyprianou_Ch06_Bridges_terminalExcursionTranslationAtSurvivingContactV2
import Theorems.hex_f1.hex_d3.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionRemainingLifetimeAdditiveV2
import Theorems.hex_57.hex_f2.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionTailLifeRegularBridgeV2
import Theorems.hex_0a.hex_67.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionTailTerminalRegularBridgeV2
import Theorems.hex_38.hex_a6.Thm_Kyprianou_Ch06_WorkerC3_stopTimeMeasurableInFiltration
import Theorems.hex_27.hex_24.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleConvergenceAlongContactStops
import Theorems.hex_01.hex_45.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockMeshLimitV3
import Theorems.hex_ea.hex_18.Thm_Kyprianou_Ch06_Bridges_priorTailJointMeasurableSurvivalV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch06_Bridges_survivalEventMeasurableV2
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_97.hex_9c.Thm_Kyprianou_Ch06_Bridges_regularClockPriorAtInverseInformationV3
import Theorems.hex_32.hex_5e.Thm_Kyprianou_Ch06_Bridges_regularClockCanonicalTailRegenerationV3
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
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let prior (s : NNReal) (w : Omega) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) := (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
    forall (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A -> MeasurableSet B -> (MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧ MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧ Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} ∧ ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ)) -> P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A /\ tail s w ∈ B} * P {w | (s : WithTop NNReal) < life w} = P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A} * P {w | (s : WithTop NNReal) < life w /\ tail s w ∈ B} := by
  intro life term config prior tail s A B hA hB hPartition
  let H : Set Omega := {w | prior s w ∈ A}
  have hStop : IsStopTime F (fun w => excursionInverseClockV2 L s w) := by
    exact (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete
      P F X L hLocal hComplete s).1
  have hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H := by
    simpa [H, prior, config] using
      Kyprianou.Ch06.Bridges.regularClockPriorAtInverseInformationV3
        P X F L hX hLocal hComplete hAdapted hIndependentOfPast hRegular s A hA
  have hMonoAE : ∀ᵐ w ∂P, Monotone (fun t : NNReal => L t w) := by
    filter_upwards [hLocal.2.2.2.1] with w hw
    exact hw.2.1
  have hMesh : ∀ u : NNReal, ∀ᵐ w ∂P, Tendsto
      (fun n : Nat => excursionInverseClockV2 L (u + 1 / ((n : NNReal) + 1)) w)
      atTop (nhds (excursionInverseClockV2 L u w)) := by
    intro u
    exact Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockMeshLimitV3
      P L hMonoAE (hRegular.mono fun w hw => hw.1)
        (hRegular.mono fun w hw => hw.2) u
  have hFactor (H : Set Omega)
      (hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H) :
      P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          P {w | (life w, term w, config w) ∈ B} := by
    simpa [life, term, config, tail] using
      Kyprianou.Ch06.Bridges.regularClockCanonicalTailRegenerationV3
        P X F L hX hLocal hComplete hAdapted hIndependentOfPast hRegular hMesh
        s H hH B hB
  have hJoint := hFactor H hH
  have hMarg :
      P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w} *
          P {w | (life w, term w, config w) ∈ B} := by
    simpa using hFactor Set.univ MeasurableSet.univ
  calc
    P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A /\ tail s w ∈ B} *
        P {w | (s : WithTop NNReal) < life w} =
      (P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail s w ∈ B}) *
        P {w | (s : WithTop NNReal) < life w} := by
          congr 1
    _ = (P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          P {w | (life w, term w, config w) ∈ B}) *
        P {w | (s : WithTop NNReal) < life w} := by rw [hJoint]
    _ = P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          (P {w | (s : WithTop NNReal) < life w} *
            P {w | (life w, term w, config w) ∈ B}) := by ac_rfl
    _ = P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} *
          P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} := by
            rw [← hMarg]
    _ = P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A} *
          P {w | (s : WithTop NNReal) < life w /\ tail s w ∈ B} := by
            congr 1
