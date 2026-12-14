-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared6.left_prefix_003_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:17.947813+00:00
-- url     : https://prove2.me/submissions/90954986-dbcb-49b0-b08b-70d2e7f53d9c

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_db.hex_67.Def_D1Bound5_SmallPairLightData6LeftRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 18
      (PairLightPrepared6.leftCached.drop 281)
      (PairLightPrepared6.leftRows.drop 281) = true := by
  first | rfl | decide
