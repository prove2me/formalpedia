-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.934232+00:00
-- url     : https://prove2.me/submissions/db14ebe0-3073-423f-9337-b91eddbb8426

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
import Definitions.hex_2c.hex_1a.Def_D1Bound5_SmallPairLightData19LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared19.leftCached.map Prod.fst = PairLightPrepared19.leftVertices) = true := by
  first | rfl | decide
