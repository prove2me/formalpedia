-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared8.right_prefix_004_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:32.050941+00:00
-- url     : https://prove2.me/submissions/78e43ebf-f55b-40f8-add4-fd9094f1da13

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0d.hex_69.Def_D1Bound5_SmallPairLightData8RightCached_Definitions
import Definitions.hex_28.hex_4c.Def_D1Bound5_SmallPairLightData8RightRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 16
      (PairLightPrepared8.rightCached.drop 289)
      (PairLightPrepared8.rightRows.drop 289) = true := by
  first | rfl | decide
