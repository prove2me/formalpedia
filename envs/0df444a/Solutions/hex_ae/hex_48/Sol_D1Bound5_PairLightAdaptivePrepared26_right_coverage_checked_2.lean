-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared26.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.874535+00:00
-- url     : https://prove2.me/submissions/39259d0c-ea91-49df-8f96-a4f244fae3f2

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a4.hex_f5.Def_D1Bound5_SmallPairLightData26_Definitions_008
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared26.rightCached.map Prod.fst = PairLightPrepared26.rightVertices) = true := by
  first | rfl | decide
