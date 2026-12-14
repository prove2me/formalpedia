-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared36.right_parallel_002_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:06.993992+00:00
-- url     : https://prove2.me/submissions/f3c261fd-1292-4f69-8cdc-b8b20696b0b0

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_13.hex_c7.Def_D1Bound5_SmallPairLightData36RightRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 12
      (PairLightPrepared36.rightCached.drop 191) (PairLightPrepared36.rightRows.drop 191) = true := by
  first | rfl | decide
