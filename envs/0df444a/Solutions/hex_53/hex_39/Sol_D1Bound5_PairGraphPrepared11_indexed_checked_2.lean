-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared11.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.89376+00:00
-- url     : https://prove2.me/submissions/261dcb30-055f-41b0-ad0f-4d4b4dd362fa

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_a4.hex_36.Def_D1Bound5_SmallPairGraphInputs11_Definitions_001
import Definitions.hex_b9.hex_09.Def_D1Bound5_SmallPairGraphWitnessData11_Definitions_001
import Definitions.hex_8a.hex_32.Def_D1Bound5_SmallPairGraphWitnessData11_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared11
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_11 smallPairB_11 anchorRoot
      (10^1100) smallPairClosure_11 witnesses destinations = true := by
  first | rfl | decide
