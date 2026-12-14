-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.left_prefix_001_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:29.298117+00:00
-- url     : https://prove2.me/submissions/7063a36f-325d-4b1f-92b1-d88346ceb28f

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_73.hex_d5.Def_D1Bound5_SmallPairLightData39LeftCached_Definitions
import Definitions.hex_00.hex_5a.Def_D1Bound5_SmallPairLightData39LeftRows_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 24
      (PairLightPrepared39.leftCached.drop 97)
      (PairLightPrepared39.leftRows.drop 97) = true := by
  first | rfl | decide
