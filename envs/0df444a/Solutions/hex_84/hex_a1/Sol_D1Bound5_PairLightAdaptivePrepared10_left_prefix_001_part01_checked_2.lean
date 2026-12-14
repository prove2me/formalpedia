-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared10.left_prefix_001_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:25.603449+00:00
-- url     : https://prove2.me/submissions/c92f863d-0320-4a8f-9084-d8826ec0409f

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a5.hex_2b.Def_D1Bound5_SmallPairLightData10LeftCached_Definitions
import Definitions.hex_0d.hex_14.Def_D1Bound5_SmallPairLightData10LeftRows_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 13
      (PairLightPrepared10.leftCached.drop 84)
      (PairLightPrepared10.leftRows.drop 84) = true := by
  first | rfl | decide
