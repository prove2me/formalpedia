-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.556477+00:00
-- url     : https://prove2.me/submissions/cbf1ca95-8f9f-4050-a6e0-2be25a50c65f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_65.Def_D1Bound5_SmallPairLightData15LeftCached_Definitions
import Definitions.hex_1a.hex_b6.Def_D1Bound5_SmallPairLightData15LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared15.leftCached.map Prod.fst = PairLightPrepared15.leftVertices) = true := by
  first | rfl | decide
