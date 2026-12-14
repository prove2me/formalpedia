-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared12.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.710179+00:00
-- url     : https://prove2.me/submissions/5880773b-66ba-4cd5-b658-137429fac008

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_76.hex_4e.Def_D1Bound5_SmallPairLightData12_Definitions_001
import Definitions.hex_b2.hex_1a.Def_D1Bound5_SmallPairLightData12_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared12.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared12.sieve x.1)) = true := by
  first | rfl | decide
