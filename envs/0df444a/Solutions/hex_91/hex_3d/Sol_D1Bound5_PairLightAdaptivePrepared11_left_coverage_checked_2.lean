-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared11.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.852265+00:00
-- url     : https://prove2.me/submissions/947a80ab-9914-4bae-afe9-9c96793b4ec4

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b5.hex_5d.Def_D1Bound5_SmallPairLightData11Left_Definitions_001
import Definitions.hex_8b.hex_cd.Def_D1Bound5_SmallPairLightData11Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared11.leftCached.map Prod.fst = PairLightPrepared11.leftVertices) = true := by
  first | rfl | decide
