-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.72456+00:00
-- url     : https://prove2.me/submissions/3a9bc7a7-8cfc-4a41-9432-ec8ee7370eb5

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_fd.hex_78.Def_D1Bound5_SmallPairLightData7RightCached_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared7.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared7.sieve x.1)) = true := by
  first | rfl | decide
