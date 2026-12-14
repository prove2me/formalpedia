-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared47.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.728495+00:00
-- url     : https://prove2.me/submissions/18c37bd7-2ad4-4a26-8106-70d0239bd9a5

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
import Definitions.hex_0f.hex_3d.Def_D1Bound5_SmallPairGraphInputs47_Definitions_001
import Definitions.hex_a1.hex_b9.Def_D1Bound5_SmallPairGraphWitnessData47_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared47
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_47 smallPairB_47 anchorRoot
      (10^1100) smallPairClosure_47 witnesses destinations = true := by
  first | rfl | decide
