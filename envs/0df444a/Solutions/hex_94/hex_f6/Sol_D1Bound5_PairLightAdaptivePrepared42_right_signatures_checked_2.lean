-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared42.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.015829+00:00
-- url     : https://prove2.me/submissions/a7d1c2d3-0174-47ae-8823-c9bfc6488ba5

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_09.hex_f6.Def_D1Bound5_SmallPairLightData42_Definitions_001
import Definitions.hex_01.hex_d0.Def_D1Bound5_SmallPairLightData42_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared42.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared42.sieve x.1)) = true := by
  first | rfl | decide
