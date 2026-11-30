-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.positiveRegularityInfiniteJumpVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:55:36.236536+00:00
-- url     : https://prove2.me/submissions/a4e26343-52d6-4062-9498-844e2f58258e

import Theorems.hex_d2.hex_db.Thm_Kyprianou_Ch06_WorkerA_irregularPositiveNegativeIncrementBound
import Theorems.hex_29.hex_ac.Thm_Kyprianou_Ch06_WorkerA_negativeIncrementBoundImpliesFiniteJumpVariation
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
    (hZ : sigma2 = 0)
    (hInfinite : (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) = ⊤) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) := by
  by_contra h
  have hb := WorkerA.irregularPositiveNegativeIncrementBound P X hX h
  exact (ne_of_lt (WorkerA.negativeIncrementBoundImpliesFiniteJumpVariation
    P X hX b sigma2 nu hTriplet hb)) hInfinite
