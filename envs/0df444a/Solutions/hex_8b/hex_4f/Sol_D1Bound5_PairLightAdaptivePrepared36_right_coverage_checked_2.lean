-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared36.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.67073+00:00
-- url     : https://prove2.me/submissions/9ce38a2c-e92e-47d0-8c7b-26167f2cccf1

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_cc.hex_12.Def_D1Bound5_SmallPairLightData36RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared36.rightCached.map Prod.fst = PairLightPrepared36.rightVertices) = true := by
  first | rfl | decide
