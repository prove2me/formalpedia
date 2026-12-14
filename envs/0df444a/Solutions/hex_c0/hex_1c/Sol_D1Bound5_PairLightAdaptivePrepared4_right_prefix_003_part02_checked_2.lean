-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared4.right_prefix_003_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:32.688501+00:00
-- url     : https://prove2.me/submissions/02262434-20d4-4c6f-946d-73b4a80278c1

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_13.hex_2e.Def_D1Bound5_SmallPairLightData4RightRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 23
      (PairLightPrepared4.rightCached.drop 296)
      (PairLightPrepared4.rightRows.drop 296) = true := by
  first | rfl | decide
