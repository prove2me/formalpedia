-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared13.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.062037+00:00
-- url     : https://prove2.me/submissions/8ca38fe5-f47d-4088-a14f-3470ab56edb9

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c3.hex_5e.Def_D1Bound5_SmallPairLightData13_Definitions_001
import Definitions.hex_d8.hex_5a.Def_D1Bound5_SmallPairLightData13_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared13.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared13.sieve x.1)) = true := by
  first | rfl | decide
