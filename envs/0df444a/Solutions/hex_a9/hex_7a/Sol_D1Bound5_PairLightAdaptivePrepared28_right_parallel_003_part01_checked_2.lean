-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared28.right_parallel_003_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:06.971084+00:00
-- url     : https://prove2.me/submissions/b39639bb-20da-4979-87ea-2a30ea3ba1cc

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ca.hex_5c.Def_D1Bound5_SmallPairLightData28RightCached_Definitions
import Definitions.hex_b6.hex_d1.Def_D1Bound5_SmallPairLightData28RightRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 12
      (PairLightPrepared28.rightCached.drop 347) (PairLightPrepared28.rightRows.drop 347) = true := by
  first | rfl | decide
