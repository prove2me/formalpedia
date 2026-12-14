-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared18.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.418484+00:00
-- url     : https://prove2.me/submissions/91593ded-2889-4bc0-a5d7-3ca59d5ce087

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_f0.hex_44.Def_D1Bound5_SmallPairLightData18_Definitions_001
import Definitions.hex_11.hex_67.Def_D1Bound5_SmallPairLightData18_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared18.leftCached.map Prod.fst = PairLightPrepared18.leftVertices) = true := by
  first | rfl | decide
