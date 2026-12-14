-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.583387+00:00
-- url     : https://prove2.me/submissions/4677dbd2-c581-4373-a3dc-a1c89cf3ade7

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared23.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared23.sieve x.1)) = true := by
  first | rfl | decide
