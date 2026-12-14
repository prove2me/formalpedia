-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared25.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.376538+00:00
-- url     : https://prove2.me/submissions/208c3fd8-cfce-4642-a0cd-b0e8fd7e2091

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001
import Definitions.hex_01.hex_e5.Def_D1Bound5_SmallPairLightData25Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared25.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared25.sieve x.1)) = true := by
  first | rfl | decide
