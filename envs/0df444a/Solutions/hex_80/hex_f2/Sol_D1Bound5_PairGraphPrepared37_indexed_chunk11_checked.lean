-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared37.indexed_chunk11_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:19:31.214076+00:00
-- url     : https://prove2.me/submissions/f295dbef-7679-408e-a6d2-71bbcbadb27d

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_7c.hex_dc.Def_D1Bound5_PairClosureIndexedChunks_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_b4.hex_cf.Def_D1Bound5_SmallPairGraphInputs37_Definitions_001
import Definitions.hex_2d.hex_10.Def_D1Bound5_SmallPairGraphInputs37_Definitions_002
import Definitions.hex_e1.hex_0c.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_001
import Definitions.hex_7f.hex_dc.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_003

section
namespace D1Bound5.PairGraphPrepared37
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Full original vertex list and both signs; only aligned row lists are sliced. -/
theorem _root_.solution :
    pairIndexedWitnessesPrefixBool smallPairA_37 smallPairB_37 anchorRoot
      (10^1100) smallPairClosure_37 42
      (witnesses.drop 704) (destinations.drop 704) = true := by
  decide +kernel

end D1Bound5.PairGraphPrepared37
end
