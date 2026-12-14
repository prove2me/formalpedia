-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.left_prefix_001_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:54.653075+00:00
-- url     : https://prove2.me/submissions/15580e30-14c0-4de1-a5b6-bb0a086abe8d

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
import Definitions.hex_c9.hex_d5.Def_D1Bound5_SmallPairLightData19LeftRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 24
      (PairLightPrepared19.leftCached.drop 125)
      (PairLightPrepared19.leftRows.drop 125) = true := by
  first | rfl | decide
