-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.left_prefix_002_part05_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:53.382549+00:00
-- url     : https://prove2.me/submissions/0740b102-e353-48f1-80a7-088428633778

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
      (PairLightPrepared19.leftCached.drop 368)
      (PairLightPrepared19.leftRows.drop 368) = true := by
  first | rfl | decide
