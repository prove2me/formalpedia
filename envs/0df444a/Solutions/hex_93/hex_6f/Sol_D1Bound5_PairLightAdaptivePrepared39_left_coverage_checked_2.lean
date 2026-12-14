-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.540507+00:00
-- url     : https://prove2.me/submissions/bd16f60c-efb4-4e86-8a77-fc526e27778a

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_73.hex_d5.Def_D1Bound5_SmallPairLightData39LeftCached_Definitions
import Definitions.hex_b7.hex_1f.Def_D1Bound5_SmallPairLightData39LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared39.leftCached.map Prod.fst = PairLightPrepared39.leftVertices) = true := by
  first | rfl | decide
