-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared9.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.670398+00:00
-- url     : https://prove2.me/submissions/68a9d5c7-3cc4-4322-86d1-04b98ed7af29

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8e.hex_e4.Def_D1Bound5_SmallPairLightData9_Definitions_001
import Definitions.hex_4b.hex_5a.Def_D1Bound5_SmallPairLightData9_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared9.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared9.sieve x.1)) = true := by
  first | rfl | decide
