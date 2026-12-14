-- Prove2me | solution 2 for D1Bound5.PairLightClosurePrepared14.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:42.525896+00:00
-- url     : https://prove2.me/submissions/e185ee84-3ac1-4a05-a1fd-6de323babf33

import Init
import Mathlib.Algebra.Order.Ring.Abs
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
import Definitions.hex_66.hex_89.Def_D1Bound5_SmallPairGraphInputs14_Definitions_001
import Definitions.hex_17.hex_f2.Def_D1Bound5_SmallPairGraphInputs14_Definitions_002
import Definitions.hex_e6.hex_3a.Def_D1Bound5_SmallPairGraphWitnessData14_Definitions_001
import Definitions.hex_16.hex_83.Def_D1Bound5_SmallPairGraphWitnessData14_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairIndexedWitnessesCheckedBool smallPairA_14 smallPairB_14 PairGraphPrepared14.anchorRoot
      (10^1100) smallPairClosure_14 PairGraphPrepared14.witnesses PairGraphPrepared14.destinations = true := by
  first | rfl | decide
