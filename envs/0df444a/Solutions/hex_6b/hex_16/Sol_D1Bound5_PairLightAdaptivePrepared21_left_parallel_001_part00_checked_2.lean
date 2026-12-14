-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared21.left_parallel_001_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:33.662597+00:00
-- url     : https://prove2.me/submissions/38d50472-3608-42f0-8899-ac0e95013574

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0f.hex_83.Def_D1Bound5_SmallPairLightData21LeftCached_Definitions
import Definitions.hex_e3.hex_96.Def_D1Bound5_SmallPairLightData21LeftRows_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 12
      (PairLightPrepared21.leftCached.drop 82) (PairLightPrepared21.leftRows.drop 82) = true := by
  first | rfl | decide
