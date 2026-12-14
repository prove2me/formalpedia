-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared28.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.665433+00:00
-- url     : https://prove2.me/submissions/e3465259-ec06-4426-a84c-fbe084727a98

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_62.hex_b9.Def_D1Bound5_SmallPairLightData28LeftCached_Definitions
import Definitions.hex_09.hex_1d.Def_D1Bound5_SmallPairLightData28LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared28.leftCached.map Prod.fst = PairLightPrepared28.leftVertices) = true := by
  first | rfl | decide
