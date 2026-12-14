-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared11.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.884516+00:00
-- url     : https://prove2.me/submissions/4e306e48-8f43-4de5-bf85-79898759cf06

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b5.hex_5d.Def_D1Bound5_SmallPairLightData11Left_Definitions_001
import Definitions.hex_2e.hex_41.Def_D1Bound5_SmallPairLightData11Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared11.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared11.sieve x.1)) = true := by
  first | rfl | decide
