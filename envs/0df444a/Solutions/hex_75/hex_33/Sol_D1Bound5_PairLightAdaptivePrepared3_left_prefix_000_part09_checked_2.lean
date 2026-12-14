-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared3.left_prefix_000_part09_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:48:14.639925+00:00
-- url     : https://prove2.me/submissions/c19d22b7-d370-4d54-9146-8c33d18993ce

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_36.hex_37.Def_D1Bound5_SmallPairLightData3LeftRows_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_56.hex_8f.Def_D1Bound5_SmallPairLightData3Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 4
      (PairLightPrepared3.leftCached.drop 108)
      (PairLightPrepared3.leftRows.drop 108) = true := by
  first | rfl | decide
