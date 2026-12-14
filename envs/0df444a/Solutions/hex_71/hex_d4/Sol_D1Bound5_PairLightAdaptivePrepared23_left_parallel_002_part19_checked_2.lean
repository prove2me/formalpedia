-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.left_parallel_002_part19_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:48:01.933722+00:00
-- url     : https://prove2.me/submissions/97f38820-afa6-44e9-97cf-33ee0cd5ef99

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b8.hex_c2.Def_D1Bound5_SmallPairLightData23LeftCached_Definitions
import Definitions.hex_34.hex_c7.Def_D1Bound5_SmallPairLightData23LeftRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.leftCached.drop 440) (PairLightPrepared23.leftRows.drop 440) = true := by
  first | rfl | decide
