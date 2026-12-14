-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.left_parallel_001_part06_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:43.277485+00:00
-- url     : https://prove2.me/submissions/f82300cd-f32a-44dd-96a5-cf810b315f35

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_65.Def_D1Bound5_SmallPairLightData15LeftCached_Definitions
import Definitions.hex_ff.hex_06.Def_D1Bound5_SmallPairLightData15LeftRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 12
      (PairLightPrepared15.leftCached.drop 164) (PairLightPrepared15.leftRows.drop 164) = true := by
  first | rfl | decide
