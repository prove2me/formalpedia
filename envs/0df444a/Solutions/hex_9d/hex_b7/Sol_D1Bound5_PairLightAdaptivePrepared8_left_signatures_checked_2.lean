-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared8.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.538634+00:00
-- url     : https://prove2.me/submissions/40e1213c-c4d7-4017-9e34-81b03f918017

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_76.Def_D1Bound5_SmallPairLightData8LeftCached_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared8.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared8.sieve x.1)) = true := by
  first | rfl | decide
