-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared20.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:35.290462+00:00
-- url     : https://prove2.me/submissions/072f48ff-0cf7-4f54-ab23-8d5a8d9f8d97

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0a.hex_c1.Def_D1Bound5_SmallPairLightData20_Definitions_001
import Definitions.hex_33.hex_45.Def_D1Bound5_SmallPairLightData20_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared20.leftCached.map Prod.fst = PairLightPrepared20.leftVertices) = true := by
  first | rfl | decide
