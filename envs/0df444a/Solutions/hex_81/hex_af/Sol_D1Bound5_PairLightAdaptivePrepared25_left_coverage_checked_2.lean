-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared25.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.915221+00:00
-- url     : https://prove2.me/submissions/0070f9ac-64ab-45a5-b3d3-5279b50bd401

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001
import Definitions.hex_01.hex_e5.Def_D1Bound5_SmallPairLightData25Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared25.leftCached.map Prod.fst = PairLightPrepared25.leftVertices) = true := by
  first | rfl | decide
