-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared38.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.952263+00:00
-- url     : https://prove2.me/submissions/5373e20f-4442-4741-aebb-22117a6c1e78

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d4.hex_c6.Def_D1Bound5_SmallPairLightData38_Definitions_001
import Definitions.hex_b4.hex_08.Def_D1Bound5_SmallPairLightData38_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared38.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared38.sieve x.1)) = true := by
  first | rfl | decide
