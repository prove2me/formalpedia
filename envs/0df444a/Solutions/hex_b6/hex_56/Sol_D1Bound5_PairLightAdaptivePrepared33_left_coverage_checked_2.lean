-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared33.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.051137+00:00
-- url     : https://prove2.me/submissions/624ccfd3-cb99-41d4-bc0c-355a83f25ef6

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3f.hex_c7.Def_D1Bound5_SmallPairLightData33_Definitions_001
import Definitions.hex_d9.hex_c6.Def_D1Bound5_SmallPairLightData33_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared33.leftCached.map Prod.fst = PairLightPrepared33.leftVertices) = true := by
  first | rfl | decide
