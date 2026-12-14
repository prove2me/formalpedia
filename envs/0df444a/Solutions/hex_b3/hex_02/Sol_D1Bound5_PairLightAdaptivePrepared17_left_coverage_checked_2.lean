-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared17.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.392911+00:00
-- url     : https://prove2.me/submissions/47949c31-56dc-4f51-a54e-1de78aff2834

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d5.hex_b1.Def_D1Bound5_SmallPairLightData17_Definitions_001
import Definitions.hex_23.hex_3d.Def_D1Bound5_SmallPairLightData17_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared17.leftCached.map Prod.fst = PairLightPrepared17.leftVertices) = true := by
  first | rfl | decide
