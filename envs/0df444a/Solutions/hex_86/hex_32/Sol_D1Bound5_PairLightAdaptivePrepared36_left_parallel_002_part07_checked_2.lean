-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared36.left_parallel_002_part07_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:40.377671+00:00
-- url     : https://prove2.me/submissions/f871f8e0-6662-4844-8c63-8d3985488e37

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7b.hex_61.Def_D1Bound5_SmallPairLightData36LeftCached_Definitions
import Definitions.hex_ca.hex_d2.Def_D1Bound5_SmallPairLightData36LeftRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 12
      (PairLightPrepared36.leftCached.drop 251) (PairLightPrepared36.leftRows.drop 251) = true := by
  first | rfl | decide
