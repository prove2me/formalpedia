-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared12.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.305571+00:00
-- url     : https://prove2.me/submissions/b31cb463-2acd-4011-afb0-460d2e3b9620

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c1.hex_0c.Def_D1Bound5_SmallPairLightData12_Definitions_004
import Definitions.hex_f6.hex_a6.Def_D1Bound5_SmallPairLightData12_Definitions_005
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared12.rightCached.map Prod.fst = PairLightPrepared12.rightVertices) = true := by
  first | rfl | decide
