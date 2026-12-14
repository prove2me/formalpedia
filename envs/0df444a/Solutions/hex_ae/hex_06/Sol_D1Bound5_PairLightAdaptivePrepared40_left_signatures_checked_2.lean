-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared40.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.792201+00:00
-- url     : https://prove2.me/submissions/c4390ee5-ce0d-4425-8dfa-15f60eb21cba

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_08.hex_93.Def_D1Bound5_SmallPairLightData40_Definitions_001
import Definitions.hex_48.hex_e4.Def_D1Bound5_SmallPairLightData40_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared40.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared40.sieve x.1)) = true := by
  first | rfl | decide
