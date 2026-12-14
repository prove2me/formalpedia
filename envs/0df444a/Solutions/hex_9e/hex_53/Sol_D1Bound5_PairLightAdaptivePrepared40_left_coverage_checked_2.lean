-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared40.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.048816+00:00
-- url     : https://prove2.me/submissions/e58b9306-fe08-4179-a5e8-cb2cb9f24315

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_08.hex_93.Def_D1Bound5_SmallPairLightData40_Definitions_001
import Definitions.hex_48.hex_e4.Def_D1Bound5_SmallPairLightData40_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared40.leftCached.map Prod.fst = PairLightPrepared40.leftVertices) = true := by
  first | rfl | decide
