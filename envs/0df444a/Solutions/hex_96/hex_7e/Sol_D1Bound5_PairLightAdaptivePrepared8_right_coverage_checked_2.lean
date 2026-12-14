-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared8.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.728909+00:00
-- url     : https://prove2.me/submissions/ca67fbed-ed6f-45f9-8c1b-2df97f0362ea

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0d.hex_69.Def_D1Bound5_SmallPairLightData8RightCached_Definitions
import Definitions.hex_f7.hex_5e.Def_D1Bound5_SmallPairLightData8RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared8.rightCached.map Prod.fst = PairLightPrepared8.rightVertices) = true := by
  first | rfl | decide
