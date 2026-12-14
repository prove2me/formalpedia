-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.305679+00:00
-- url     : https://prove2.me/submissions/f3a5aadb-9675-469c-af5f-477ee5a35a32

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_c3.hex_93.Def_D1Bound5_SmallPairLightData19RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared19.rightCached.map Prod.fst = PairLightPrepared19.rightVertices) = true := by
  first | rfl | decide
