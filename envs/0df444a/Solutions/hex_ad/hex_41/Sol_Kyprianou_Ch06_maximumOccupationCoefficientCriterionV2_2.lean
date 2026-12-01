-- Prove2me | solution 2 for Kyprianou.Ch06.maximumOccupationCoefficientCriterionV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:20:27.153163+00:00
-- url     : https://prove2.me/submissions/8623496f-a5e4-4027-9945-1f2ccfe74a9b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_52.hex_6a.Thm_Kyprianou_Ch06_WorkerC_negativeRegularOccupationZero
import Theorems.hex_f8.hex_5d.Thm_Kyprianou_Ch06_WorkerC_maximumOccupationPositiveCriterion
import Theorems.hex_74.hex_de.Thm_Kyprianou_Ch06_WorkerC_irregularNegativeOccupationProportionality
import Theorems.hex_d6.hex_1e.Thm_Kyprianou_Ch06_WorkerC3_negativeEntranceRegularityDichotomy
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Theorem 6.8 assembled from the negative regularity dichotomy,
occupation proportionality, and the existing coefficient criterion. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L) :
    ∃ a : NNReal,
      (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) ∧
      (0 < a ↔
      ((∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |X (times i.succ) omega -
                  X (times i.castSucc) omega|) ≤ C) ∧
        IsIrregularFor P X 0 (Set.Iio 0))) := by
  rcases WorkerC3.negativeEntranceRegularityDichotomy P X hX with hNegativeRegular | hNegativeIrregular
  · have hZero :=
      WorkerC.negativeRegularOccupationZero P X hX hNegativeRegular
    have hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
        (∫ s in Set.Icc (0 : NNReal) t,
          if X s omega = runningMaximum X s omega
          then (1 : Real) else 0
            ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (0 : Real) * (L t omega : Real) := by
      filter_upwards [hZero] with omega homega
      intro t
      rw [homega t]
      norm_num
    exact ⟨0, hOccupation,
      WorkerC.maximumOccupationPositiveCriterion
        P F X L hX hClosedRegular hL 0 hOccupation⟩
  · obtain ⟨a, hOccupation⟩ :=
      WorkerC.irregularNegativeOccupationProportionality
        P F X L hX hClosedRegular hL hNegativeIrregular
    exact ⟨a, hOccupation,
      WorkerC.maximumOccupationPositiveCriterion
        P F X L hX hClosedRegular hL a hOccupation⟩
