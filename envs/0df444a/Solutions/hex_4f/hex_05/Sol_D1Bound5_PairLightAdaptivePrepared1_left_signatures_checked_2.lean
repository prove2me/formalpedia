-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared1.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.766174+00:00
-- url     : https://prove2.me/submissions/3d4b73a2-31dc-49a7-8045-87b17bdfbc27

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001
import Definitions.hex_76.hex_03.Def_D1Bound5_SmallPairLightData1Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared1.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared1.sieve x.1)) = true := by
  first | rfl | decide
