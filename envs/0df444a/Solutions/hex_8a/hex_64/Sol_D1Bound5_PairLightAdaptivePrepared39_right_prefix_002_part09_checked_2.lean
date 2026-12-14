-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.right_prefix_002_part09_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:36.538498+00:00
-- url     : https://prove2.me/submissions/6926a454-3484-4213-99a6-ad9da6e2d5d5

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_5e.hex_1f.Def_D1Bound5_SmallPairLightData39RightRows_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 4
      (PairLightPrepared39.rightCached.drop 452)
      (PairLightPrepared39.rightRows.drop 452) = true := by
  first | rfl | decide
