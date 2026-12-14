-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared9.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.806367+00:00
-- url     : https://prove2.me/submissions/5c98048a-181d-4354-a570-64353a181ee2

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8e.hex_e4.Def_D1Bound5_SmallPairLightData9_Definitions_001
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared9.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared9.sieve x.1)) = true := by
  first | rfl | decide
