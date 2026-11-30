-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.positiveOccupationForcesVariationIrregularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:15:32.391767+00:00
-- url     : https://prove2.me/submissions/74644183-1426-42c4-8a20-59edb8223c52

import Theorems.hex_76.hex_0c.Thm_Kyprianou_Ch06_WorkerC_maximumInfimumPairLaw
import Theorems.hex_b7.hex_53.Thm_Kyprianou_Ch06_WorkerC_negativeIrregularIffPositiveContactOccupation
import Theorems.hex_24.hex_9b.Thm_Kyprianou_Ch06_WorkerC_positiveOccupationCoefficientIffPositiveIntegral
import Theorems.hex_43.hex_66.Thm_Kyprianou_Ch06_WorkerC_negativeIrregularForcesPathBV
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
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (a : NNReal)
    (hOccupation : (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))) :
    0 < a →
      ((∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |X (times i.succ) omega -
                  X (times i.castSucc) omega|) ≤ C) ∧
        IsIrregularFor P X 0 (Set.Iio 0)) := by
  intro ha
  have hdual := Kyprianou.Ch06.WorkerC.maximumInfimumPairLaw P X hX
  have hi := (Kyprianou.Ch06.WorkerC.negativeIrregularIffPositiveContactOccupation P X hX hdual).2
    ((Kyprianou.Ch06.WorkerC.positiveOccupationCoefficientIffPositiveIntegral P F X L hX hClosedRegular hL a hOccupation).1 ha)
  exact ⟨Kyprianou.Ch06.WorkerC.negativeIrregularForcesPathBV P X hX hi, hi⟩
