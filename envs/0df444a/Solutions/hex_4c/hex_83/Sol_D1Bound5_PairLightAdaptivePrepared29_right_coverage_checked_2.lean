-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared29.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.414107+00:00
-- url     : https://prove2.me/submissions/f9853135-aa34-434f-84df-06fe9917e9d4

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_91.Def_D1Bound5_SmallPairLightData29Right_Definitions_001
import Definitions.hex_5d.hex_64.Def_D1Bound5_SmallPairLightData29Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared29.rightCached.map Prod.fst = PairLightPrepared29.rightVertices) = true := by
  first | rfl | decide
