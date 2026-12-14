-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.left_parallel_002_part08_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:36.378996+00:00
-- url     : https://prove2.me/submissions/a746e335-f01b-4a2c-8641-57b5101a4973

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
      (PairLightPrepared23.leftCached.drop 308) (PairLightPrepared23.leftRows.drop 308) = true := by
  first | rfl | decide
