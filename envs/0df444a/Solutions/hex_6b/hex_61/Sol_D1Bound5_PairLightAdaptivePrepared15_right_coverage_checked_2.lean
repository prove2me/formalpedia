-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.827769+00:00
-- url     : https://prove2.me/submissions/85347b64-ee52-425c-b3a7-fc993f91e9a2

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_8a.hex_96.Def_D1Bound5_SmallPairLightData15RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared15.rightCached.map Prod.fst = PairLightPrepared15.rightVertices) = true := by
  first | rfl | decide
