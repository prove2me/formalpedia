-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared48.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.997598+00:00
-- url     : https://prove2.me/submissions/0f4df47d-60b4-46a7-9114-4035714370f2

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_8e.hex_f6.Def_D1Bound5_SmallPairLightData48Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared48.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared48.sieve x.1)) = true := by
  first | rfl | decide
