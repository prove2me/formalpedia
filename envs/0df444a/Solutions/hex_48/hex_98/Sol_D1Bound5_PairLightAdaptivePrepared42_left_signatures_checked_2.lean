-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared42.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.609335+00:00
-- url     : https://prove2.me/submissions/31d6acd7-a518-47f9-a36f-2d056bb6c0d7

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_09.hex_f6.Def_D1Bound5_SmallPairLightData42_Definitions_001
import Definitions.hex_6c.hex_de.Def_D1Bound5_SmallPairLightData42_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared42.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared42.sieve x.1)) = true := by
  first | rfl | decide
