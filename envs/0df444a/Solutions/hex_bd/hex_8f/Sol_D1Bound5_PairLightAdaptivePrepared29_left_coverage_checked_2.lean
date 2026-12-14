-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared29.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.809508+00:00
-- url     : https://prove2.me/submissions/07f38d9b-4565-4c1c-9c66-b016e872d668

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_60.hex_45.Def_D1Bound5_SmallPairLightData29Left_Definitions_001
import Definitions.hex_42.hex_f3.Def_D1Bound5_SmallPairLightData29Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared29.leftCached.map Prod.fst = PairLightPrepared29.leftVertices) = true := by
  first | rfl | decide
