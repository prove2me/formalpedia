-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared30.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.829192+00:00
-- url     : https://prove2.me/submissions/e8a6027b-6afb-4006-82e0-c0fe70add0df

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a2.hex_80.Def_D1Bound5_SmallPairLightData30RightCached_Definitions
import Definitions.hex_23.hex_41.Def_D1Bound5_SmallPairLightData30RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared30.rightCached.map Prod.fst = PairLightPrepared30.rightVertices) = true := by
  first | rfl | decide
