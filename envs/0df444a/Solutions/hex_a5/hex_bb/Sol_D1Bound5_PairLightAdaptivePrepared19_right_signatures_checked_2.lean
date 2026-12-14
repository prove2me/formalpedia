-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.948204+00:00
-- url     : https://prove2.me/submissions/7af78550-26d2-4230-9965-f0f00e321f13

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared19.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared19.sieve x.1)) = true := by
  first | rfl | decide
