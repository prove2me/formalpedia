-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared8.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.829614+00:00
-- url     : https://prove2.me/submissions/298044aa-85bb-4bbc-9e5f-6eff5e6f0b02

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0d.hex_69.Def_D1Bound5_SmallPairLightData8RightCached_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared8.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared8.sieve x.1)) = true := by
  first | rfl | decide
