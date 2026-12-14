-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared8.left_prefix_004_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:17.163581+00:00
-- url     : https://prove2.me/submissions/e7a0f098-27db-4f8e-9da6-ed0b8fcf43b8

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_76.Def_D1Bound5_SmallPairLightData8LeftCached_Definitions
import Definitions.hex_87.hex_f6.Def_D1Bound5_SmallPairLightData8LeftRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 17
      (PairLightPrepared8.leftCached.drop 322)
      (PairLightPrepared8.leftRows.drop 322) = true := by
  first | rfl | decide
