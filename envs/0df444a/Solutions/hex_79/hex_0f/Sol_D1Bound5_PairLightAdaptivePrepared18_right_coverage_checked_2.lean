-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared18.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.08414+00:00
-- url     : https://prove2.me/submissions/5c738d77-2f8c-4c96-a3f9-d1a01f0bc7aa

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3f.hex_26.Def_D1Bound5_SmallPairLightData18_Definitions_003
import Definitions.hex_a8.hex_ad.Def_D1Bound5_SmallPairLightData18_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared18.rightCached.map Prod.fst = PairLightPrepared18.rightVertices) = true := by
  first | rfl | decide
