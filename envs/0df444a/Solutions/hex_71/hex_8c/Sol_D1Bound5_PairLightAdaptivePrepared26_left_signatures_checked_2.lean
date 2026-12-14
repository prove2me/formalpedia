-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared26.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.62548+00:00
-- url     : https://prove2.me/submissions/6955623d-6d0e-45ca-8dd0-bad62bd0d88e

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001
import Definitions.hex_7e.hex_85.Def_D1Bound5_SmallPairLightData26_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared26.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared26.sieve x.1)) = true := by
  first | rfl | decide
