-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.643798+00:00
-- url     : https://prove2.me/submissions/52faea6c-1c94-4a4b-aa0f-e42491b3e822

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_58.hex_a1.Def_D1Bound5_SmallPairLightData14LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared14.leftCached.map Prod.fst = PairLightPrepared14.leftVertices) = true := by
  first | rfl | decide
