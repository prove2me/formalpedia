-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.positiveRegularityUBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:55:30.676138+00:00
-- url     : https://prove2.me/submissions/b19d4d7c-3ec1-4cb3-a223-816542f8ffe4

import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian
import Theorems.hex_5e.hex_c2.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityInfiniteJumpVariation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hUBV : ¬ (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) := by
  by_cases hZ : sigma2 = 0
  · exact WorkerA.positiveRegularityInfiniteJumpVariation P X hX b sigma2 nu hTriplet hZ
      (top_le_iff.mp (not_lt.mp (fun h => hUBV ⟨hZ,h⟩)))
  · exact WorkerA.positiveRegularityGaussian P X hX b sigma2 nu hTriplet
      (pos_iff_ne_zero.mpr hZ)
