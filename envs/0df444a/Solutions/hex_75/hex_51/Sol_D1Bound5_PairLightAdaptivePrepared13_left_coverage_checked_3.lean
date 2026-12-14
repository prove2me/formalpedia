-- Prove2me | solution 3 for D1Bound5.PairLightAdaptivePrepared13.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.3896+00:00
-- url     : https://prove2.me/submissions/e475ee21-eccc-443e-814f-c6d529f3a343

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c3.hex_5e.Def_D1Bound5_SmallPairLightData13_Definitions_001
import Definitions.hex_d8.hex_5a.Def_D1Bound5_SmallPairLightData13_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared13.leftCached.map Prod.fst = PairLightPrepared13.leftVertices) = true := by
  first | rfl | decide
