-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared43.left_prefix_002_part11_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:40.351953+00:00
-- url     : https://prove2.me/submissions/7c286fd2-2018-4d85-b7d7-d8efc24abbb4

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
import Definitions.hex_15.hex_e1.Def_D1Bound5_SmallPairLightData43Left_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 6
      (PairLightPrepared43.leftCached.drop 476)
      (PairLightPrepared43.leftRows.drop 476) = true := by
  first | rfl | decide
