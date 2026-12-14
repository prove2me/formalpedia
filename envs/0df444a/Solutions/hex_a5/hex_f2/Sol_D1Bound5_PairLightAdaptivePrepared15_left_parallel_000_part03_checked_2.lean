-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.left_parallel_000_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:34.544353+00:00
-- url     : https://prove2.me/submissions/36a0c4e3-f9e4-490e-b66d-cca44dc6785f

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
      (PairLightPrepared15.leftCached.drop 36) (PairLightPrepared15.leftRows.drop 36) = true := by
  first | rfl | decide
