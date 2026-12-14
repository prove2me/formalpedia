-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.left_prefix_001_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:23.776789+00:00
-- url     : https://prove2.me/submissions/bb7fa88b-c2cf-4954-8043-bc6d595b843d

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_90.hex_c6.Def_D1Bound5_SmallPairLightData5LeftCached_Definitions
import Definitions.hex_93.hex_95.Def_D1Bound5_SmallPairLightData5LeftRows_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 24
      (PairLightPrepared5.leftCached.drop 129)
      (PairLightPrepared5.leftRows.drop 129) = true := by
  first | rfl | decide
