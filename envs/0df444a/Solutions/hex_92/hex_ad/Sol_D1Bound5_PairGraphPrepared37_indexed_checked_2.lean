-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared37.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.130801+00:00
-- url     : https://prove2.me/submissions/6cbddac7-7e43-461c-a251-05dea65a30b7

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_b4.hex_cf.Def_D1Bound5_SmallPairGraphInputs37_Definitions_001
import Definitions.hex_2d.hex_10.Def_D1Bound5_SmallPairGraphInputs37_Definitions_002
import Definitions.hex_e1.hex_0c.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_001
import Definitions.hex_7f.hex_dc.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared37
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_37 smallPairB_37 anchorRoot
      (10^1100) smallPairClosure_37 witnesses destinations = true := by
  first | rfl | decide
