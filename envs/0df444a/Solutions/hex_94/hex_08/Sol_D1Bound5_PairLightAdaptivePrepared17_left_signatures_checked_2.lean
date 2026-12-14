-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared17.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.502408+00:00
-- url     : https://prove2.me/submissions/d6d460a6-ec0e-4067-880b-f439b601e158

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d5.hex_b1.Def_D1Bound5_SmallPairLightData17_Definitions_001
import Definitions.hex_23.hex_3d.Def_D1Bound5_SmallPairLightData17_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared17.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared17.sieve x.1)) = true := by
  first | rfl | decide
