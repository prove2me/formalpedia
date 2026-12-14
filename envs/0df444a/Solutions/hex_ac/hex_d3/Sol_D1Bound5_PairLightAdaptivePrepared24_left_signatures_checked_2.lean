-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.800714+00:00
-- url     : https://prove2.me/submissions/a7798c2c-7878-4886-8faf-8aabce823d2d

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared24.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared24.sieve x.1)) = true := by
  first | rfl | decide
