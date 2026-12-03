-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regularCanonicalTailFromTripleLawV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T19:01:15.90224+00:00
-- url     : https://prove2.me/submissions/e6c2529a-b653-48e1-93bb-bab694472e5f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_27.hex_24.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleConvergenceAlongContactStops
import Theorems.hex_38.hex_a6.Thm_Kyprianou_Ch06_WorkerC3_stopTimeMeasurableInFiltration
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_11.hex_68.Thm_Kyprianou_Ch06_Bridges_canonicalStateFromTripleMeasurableV3
import Theorems.hex_f5.hex_4a.Thm_Kyprianou_Ch06_Bridges_shiftedCanonicalTailIdentityV3
import Theorems.hex_b5.hex_fd.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifeSurvivalInverseClockIffV2
import Theorems.hex_d4.hex_6a.Thm_canonicalStateFromOriginalTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges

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
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P, Tendsto (fun n : Nat => excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w) atTop (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) (H : Set Omega)
    (hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H)
    (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hB : MeasurableSet B)
    (hPathLaw : ∀ C : Set (NNReal -> Real × Real × NNReal), MeasurableSet C ->
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
        ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C} =
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤} *
        P {w | OriginalLocalTimeTriple X L w ∈ C}) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual (w : Omega) := (life w, term w, config w)
    let tail (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w,
        ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)) )
    P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B} =
      P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} * P {w | actual w ∈ B} := by
  classical
  let C : Set (NNReal → Real × Real × NNReal) :=
    {g | canonicalStateFromTripleV3 g ∈ B}
  have hC : MeasurableSet C := by
    exact canonicalStateFromTripleMeasurableV3 hB
  have hLaw := hPathLaw C hC
  have hLifeEquiv : ∀ w : Omega,
      (s : WithTop NNReal) < totalLocalTimeV2 L w ↔
        excursionInverseClockV2 L s w ≠ ⊤ := by
    intro w
    exact canonicalExcursionLifeSurvivalInverseClockIffV2 L s w
  have hOrig : ∀ᵐ w ∂P,
      canonicalStateFromTripleV3 (OriginalLocalTimeTriple X L w) =
        (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
          preterminalExcursionConfigurationV2 X L w) := by
    filter_upwards [hRegular] with w hw
    rcases hw with ⟨_, h0⟩
    exact canonicalStateFromOriginalTripleV3 X L w h0
  have hShift := shiftedCanonicalTailIdentityV3 P X F L hX hLocal hRegular hMesh s
  let life := totalLocalTimeV2 L
  let term := terminalExcursionV2 X L
  let config := preterminalExcursionConfigurationV2 X L
  let actual (w : Omega) := (life w, term w, config w)
  let tail (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w,
      ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
  have hLeftAE : ∀ᵐ w ∂P,
      (w ∈ {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B} ↔
        w ∈ {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
          ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C}) := by
    filter_upwards [hShift] with w hShift
    change ((s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B) ↔
      (w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
        ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C)
    constructor
    · rintro ⟨hLife, hH, hTail⟩
      have hInv := (hLifeEquiv w).mp hLife
      have hEq := hShift hInv
      refine ⟨hH, hInv, ?_⟩
      change canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w) ∈ B
      simpa [hEq, tail] using hTail
    · rintro ⟨hH, hInv, hC⟩
      have hLife := (hLifeEquiv w).mpr hInv
      have hEq := hShift hInv
      refine ⟨hLife, hH, ?_⟩
      change canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w) ∈ B at hC
      simpa [hEq, tail] using hC
  have hLeft : P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B} =
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
        ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C} :=
    MeasureTheory.measure_congr (Filter.eventuallyEq_set.mpr hLeftAE)
  have hRightAE : ∀ᵐ w ∂P,
      (w ∈ {w | (s : WithTop NNReal) < life w ∧ w ∈ H} ↔
        w ∈ {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤}) := by
    filter_upwards [] with w
    change ((s : WithTop NNReal) < life w ∧ w ∈ H) ↔
      (w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤)
    constructor
    · rintro ⟨hLife, hH⟩
      exact ⟨hH, (hLifeEquiv w).mp hLife⟩
    · rintro ⟨hH, hInv⟩
      exact ⟨(hLifeEquiv w).mpr hInv, hH⟩
  have hRight : P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} =
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤} :=
    MeasureTheory.measure_congr (Filter.eventuallyEq_set.mpr hRightAE)
  have hMarginalAE : ∀ᵐ w ∂P,
      (w ∈ {w | actual w ∈ B} ↔
        w ∈ {w | OriginalLocalTimeTriple X L w ∈ C}) := by
    filter_upwards [hOrig] with w hOrig
    change (life w, term w, config w) ∈ B ↔
      canonicalStateFromTripleV3 (OriginalLocalTimeTriple X L w) ∈ B
    exact ⟨fun h => hOrig.symm ▸ h, fun h => hOrig ▸ h⟩
  have hMarginal : P {w | actual w ∈ B} =
      P {w | OriginalLocalTimeTriple X L w ∈ C} :=
    MeasureTheory.measure_congr (Filter.eventuallyEq_set.mpr hMarginalAE)
  calc
    P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B} =
        P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
          ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C} := hLeft
    _ = P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤} *
          P {w | OriginalLocalTimeTriple X L w ∈ C} := hLaw
    _ = P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} * P {w | actual w ∈ B} := by
          rw [hRight, hMarginal]


