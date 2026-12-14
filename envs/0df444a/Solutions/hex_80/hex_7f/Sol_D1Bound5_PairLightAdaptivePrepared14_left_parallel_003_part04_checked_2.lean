-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.left_parallel_003_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:43.697751+00:00
-- url     : https://prove2.me/submissions/90675bcf-611e-41a8-ac83-78ad32ed7740

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_54.hex_30.Def_D1Bound5_SmallPairLightData14LeftRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.leftCached.drop 467) (PairLightPrepared14.leftRows.drop 467) = true := by
  first | rfl | decide
