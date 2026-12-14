-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared10.left_prefix_003_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:54.59795+00:00
-- url     : https://prove2.me/submissions/eb2c6440-3e8c-4b70-9a0a-37a3f119e781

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
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 27
      (PairLightPrepared10.leftCached.drop 344)
      (PairLightPrepared10.leftRows.drop 344) = true := by
  first | rfl | decide
