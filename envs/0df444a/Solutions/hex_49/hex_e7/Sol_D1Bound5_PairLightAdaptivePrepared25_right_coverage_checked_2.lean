-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared25.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.528931+00:00
-- url     : https://prove2.me/submissions/979cdf08-fcf2-47fa-8a55-5394e395bd0b

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_10.hex_53.Def_D1Bound5_SmallPairLightData25Right_Definitions_001
import Definitions.hex_38.hex_90.Def_D1Bound5_SmallPairLightData25Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared25.rightCached.map Prod.fst = PairLightPrepared25.rightVertices) = true := by
  first | rfl | decide
