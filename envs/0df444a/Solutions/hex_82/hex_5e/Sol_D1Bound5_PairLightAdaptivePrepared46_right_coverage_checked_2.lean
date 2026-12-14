-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared46.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.275913+00:00
-- url     : https://prove2.me/submissions/afe9ffe1-641e-4219-9bed-75377a921746

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_88.hex_e8.Def_D1Bound5_SmallPairLightData46Right_Definitions_001
import Definitions.hex_ff.hex_17.Def_D1Bound5_SmallPairLightData46Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared46.rightCached.map Prod.fst = PairLightPrepared46.rightVertices) = true := by
  first | rfl | decide
