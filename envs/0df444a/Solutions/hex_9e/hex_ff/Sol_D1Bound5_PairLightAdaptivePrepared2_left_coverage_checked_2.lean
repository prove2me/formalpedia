-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared2.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.557748+00:00
-- url     : https://prove2.me/submissions/90090178-7748-4ea1-87af-e0105b161893

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_81.hex_3c.Def_D1Bound5_SmallPairLightData2_Definitions_001
import Definitions.hex_b6.hex_1a.Def_D1Bound5_SmallPairLightData2_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared2.leftCached.map Prod.fst = PairLightPrepared2.leftVertices) = true := by
  first | rfl | decide
