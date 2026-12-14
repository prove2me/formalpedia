-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.710674+00:00
-- url     : https://prove2.me/submissions/1094327a-1f71-472d-9c36-46531599e4ca

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_12.hex_f0.Def_D1Bound5_SmallPairLightData14RightCached_Definitions
import Definitions.hex_dc.hex_33.Def_D1Bound5_SmallPairLightData14RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared14.rightCached.map Prod.fst = PairLightPrepared14.rightVertices) = true := by
  first | rfl | decide
