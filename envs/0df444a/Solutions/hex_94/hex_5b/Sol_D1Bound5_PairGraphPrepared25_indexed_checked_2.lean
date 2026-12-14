-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared25.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.183756+00:00
-- url     : https://prove2.me/submissions/69267018-b8d5-47c9-9afb-05aa1862426e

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
import Definitions.hex_fd.hex_7a.Def_D1Bound5_SmallPairGraphInputs25_Definitions_001
import Definitions.hex_25.hex_89.Def_D1Bound5_SmallPairGraphInputs25_Definitions_002
import Definitions.hex_e1.hex_5f.Def_D1Bound5_SmallPairGraphWitnessData25_Definitions_001
import Definitions.hex_60.hex_49.Def_D1Bound5_SmallPairGraphWitnessData25_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared25
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_25 smallPairB_25 anchorRoot
      (10^1100) smallPairClosure_25 witnesses destinations = true := by
  first | rfl | decide
