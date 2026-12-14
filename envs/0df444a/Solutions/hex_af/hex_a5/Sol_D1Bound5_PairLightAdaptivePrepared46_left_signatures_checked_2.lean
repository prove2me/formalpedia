-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared46.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.902626+00:00
-- url     : https://prove2.me/submissions/9f871531-6dbc-4cfb-8013-bbd35dd5ad4d

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_be.hex_0a.Def_D1Bound5_SmallPairLightData46Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared46.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared46.sieve x.1)) = true := by
  first | rfl | decide
