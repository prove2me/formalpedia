-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared44.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.979856+00:00
-- url     : https://prove2.me/submissions/18990358-a39d-4394-ade3-fb614babe427

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_88.hex_59.Def_D1Bound5_SmallPairLightData44_Definitions_001
import Definitions.hex_8e.hex_3e.Def_D1Bound5_SmallPairLightData44_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared44.leftCached.map Prod.fst = PairLightPrepared44.leftVertices) = true := by
  first | rfl | decide
