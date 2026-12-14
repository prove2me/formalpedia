-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared3.right_prefix_001_part07_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:31.305669+00:00
-- url     : https://prove2.me/submissions/4604de1e-cece-42d6-9465-6b0439e213f4

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_3a.hex_2f.Def_D1Bound5_SmallPairLightData3RightCached_Definitions
import Definitions.hex_88.hex_6d.Def_D1Bound5_SmallPairLightData3RightRows_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 24
      (PairLightPrepared3.rightCached.drop 279)
      (PairLightPrepared3.rightRows.drop 279) = true := by
  first | rfl | decide
