-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared43.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.114079+00:00
-- url     : https://prove2.me/submissions/78425daa-e056-4ac5-8571-20665378f61c

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3b.hex_3f.Def_D1Bound5_SmallPairLightData43Right_Definitions_001
import Definitions.hex_9f.hex_24.Def_D1Bound5_SmallPairLightData43Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared43.rightCached.map Prod.fst = PairLightPrepared43.rightVertices) = true := by
  first | rfl | decide
