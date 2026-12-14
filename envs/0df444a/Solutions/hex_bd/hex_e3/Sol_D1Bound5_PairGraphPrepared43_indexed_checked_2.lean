-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared43.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.776516+00:00
-- url     : https://prove2.me/submissions/e8dad12d-df60-4858-993e-c6c2846f1ed3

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
import Definitions.hex_cc.hex_8c.Def_D1Bound5_SmallPairGraphInputs43_Definitions_001
import Definitions.hex_5a.hex_3b.Def_D1Bound5_SmallPairGraphInputs43_Definitions_002
import Definitions.hex_76.hex_8c.Def_D1Bound5_SmallPairGraphWitnessData43_Definitions_001
import Definitions.hex_a9.hex_c8.Def_D1Bound5_SmallPairGraphWitnessData43_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared43
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_43 smallPairB_43 anchorRoot
      (10^1100) smallPairClosure_43 witnesses destinations = true := by
  first | rfl | decide
