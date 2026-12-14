-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.left_parallel_002_part18_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:35.589671+00:00
-- url     : https://prove2.me/submissions/4ca99a46-f2e7-4e6a-a3a9-82abd9684e52

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_54.hex_30.Def_D1Bound5_SmallPairLightData14LeftRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 1
      (PairLightPrepared14.leftCached.drop 418) (PairLightPrepared14.leftRows.drop 418) = true := by
  first | rfl | decide
