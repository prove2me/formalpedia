-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared2.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.696675+00:00
-- url     : https://prove2.me/submissions/bbda5461-90e0-44de-a82e-7180c377fd88

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a9.hex_b6.Def_D1Bound5_SmallPairLightData2_Definitions_003
import Definitions.hex_84.hex_44.Def_D1Bound5_SmallPairLightData2_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared2.rightCached.map Prod.fst = PairLightPrepared2.rightVertices) = true := by
  first | rfl | decide
