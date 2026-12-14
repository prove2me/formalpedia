-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared10.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.550554+00:00
-- url     : https://prove2.me/submissions/89563a5d-dabf-44a3-84c1-daccd502f257

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8a.hex_db.Def_D1Bound5_SmallPairLightData10RightCached_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared10.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared10.sieve x.1)) = true := by
  first | rfl | decide
