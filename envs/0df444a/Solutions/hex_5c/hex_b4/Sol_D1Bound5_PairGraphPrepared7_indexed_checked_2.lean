-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared7.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.122718+00:00
-- url     : https://prove2.me/submissions/ab21af0f-3408-4aa1-a500-2a4350eb71f2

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
import Definitions.hex_a3.hex_eb.Def_D1Bound5_SmallPairGraphInputs7_Definitions_001
import Definitions.hex_b6.hex_ca.Def_D1Bound5_SmallPairGraphInputs7_Definitions_002
import Definitions.hex_be.hex_7f.Def_D1Bound5_SmallPairGraphWitnessData7_Definitions_001
import Definitions.hex_39.hex_a0.Def_D1Bound5_SmallPairGraphWitnessData7_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared7
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_7 smallPairB_7 anchorRoot
      (10^1100) smallPairClosure_7 witnesses destinations = true := by
  first | rfl | decide
