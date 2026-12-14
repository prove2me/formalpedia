-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.387036+00:00
-- url     : https://prove2.me/submissions/27631cbc-e917-489c-9535-8949f9621372

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_65.Def_D1Bound5_SmallPairLightData15LeftCached_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared15.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared15.sieve x.1)) = true := by
  first | rfl | decide
