-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared5.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.170388+00:00
-- url     : https://prove2.me/submissions/61f4f404-665b-4375-90e2-46d9ac415b2e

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
import Definitions.hex_e3.hex_4c.Def_D1Bound5_SmallPairGraphInputs5_Definitions_001
import Definitions.hex_4d.hex_5f.Def_D1Bound5_SmallPairGraphInputs5_Definitions_002
import Definitions.hex_28.hex_1b.Def_D1Bound5_SmallPairGraphWitnessData5_Definitions_001
import Definitions.hex_47.hex_c7.Def_D1Bound5_SmallPairGraphWitnessData5_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared5
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_5 smallPairB_5 anchorRoot
      (10^1100) smallPairClosure_5 witnesses destinations = true := by
  first | rfl | decide
