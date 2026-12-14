-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared48.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.578837+00:00
-- url     : https://prove2.me/submissions/6d1ab3d0-e6ae-4506-a74c-a4209b88af6c

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_64.hex_29.Def_D1Bound5_SmallPairLightData48Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared48.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared48.sieve x.1)) = true := by
  first | rfl | decide
