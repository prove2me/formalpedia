-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared44.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.947484+00:00
-- url     : https://prove2.me/submissions/6756dea5-1673-41b9-bdff-625a70590473

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_88.hex_59.Def_D1Bound5_SmallPairLightData44_Definitions_001
import Definitions.hex_be.hex_65.Def_D1Bound5_SmallPairLightData44_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared44.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared44.sieve x.1)) = true := by
  first | rfl | decide
