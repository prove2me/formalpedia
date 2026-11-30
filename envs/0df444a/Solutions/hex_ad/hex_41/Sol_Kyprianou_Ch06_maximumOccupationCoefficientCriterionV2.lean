-- Prove2me | solution 1 for Kyprianou.Ch06.maximumOccupationCoefficientCriterionV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:25:18.377323+00:00
-- url     : https://prove2.me/submissions/e8499096-39c8-4919-b22c-2f1594c24db1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d3.hex_1c.Thm_Kyprianou_Ch06_WorkerC_maximumOccupationProportionality
import Theorems.hex_f8.hex_5d.Thm_Kyprianou_Ch06_WorkerC_maximumOccupationPositiveCriterion
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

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
  obtain ⟨a, ha⟩ := Kyprianou.Ch06.WorkerC.maximumOccupationProportionality
    P F X L hX hClosedRegular hL
  exact ⟨a, ha, Kyprianou.Ch06.WorkerC.maximumOccupationPositiveCriterion
    P F X L hX hClosedRegular hL a ha⟩
