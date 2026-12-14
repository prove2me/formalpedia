-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared20.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.440166+00:00
-- url     : https://prove2.me/submissions/e044b04b-48fc-4873-80d7-727baa3caf65

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_90.hex_b1.Def_D1Bound5_SmallPairLightData20_Definitions_003
import Definitions.hex_a1.hex_8f.Def_D1Bound5_SmallPairLightData20_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared20.rightCached.map Prod.fst = PairLightPrepared20.rightVertices) = true := by
  first | rfl | decide
