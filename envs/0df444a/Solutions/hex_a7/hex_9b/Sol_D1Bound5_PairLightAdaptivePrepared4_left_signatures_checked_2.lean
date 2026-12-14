-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared4.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.698931+00:00
-- url     : https://prove2.me/submissions/23925f68-5ae8-498d-a648-8fdf2cda46a2

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cf.hex_d8.Def_D1Bound5_SmallPairLightData4LeftCached_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared4.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared4.sieve x.1)) = true := by
  first | rfl | decide
