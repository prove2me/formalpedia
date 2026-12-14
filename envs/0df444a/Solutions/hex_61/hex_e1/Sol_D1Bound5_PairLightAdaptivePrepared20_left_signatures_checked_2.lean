-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared20.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.046101+00:00
-- url     : https://prove2.me/submissions/7b6a889e-53cf-41ee-8e95-eb7e3e312aa5

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0a.hex_c1.Def_D1Bound5_SmallPairLightData20_Definitions_001
import Definitions.hex_33.hex_45.Def_D1Bound5_SmallPairLightData20_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared20.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared20.sieve x.1)) = true := by
  first | rfl | decide
