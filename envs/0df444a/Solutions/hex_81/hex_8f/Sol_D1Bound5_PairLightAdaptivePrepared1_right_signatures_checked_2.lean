-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared1.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.863479+00:00
-- url     : https://prove2.me/submissions/d4d8356c-085d-4592-a70d-514164cbd634

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001
import Definitions.hex_87.hex_a8.Def_D1Bound5_SmallPairLightData1Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared1.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared1.sieve x.1)) = true := by
  first | rfl | decide
