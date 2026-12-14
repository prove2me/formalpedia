-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.right_prefix_001_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:32.478868+00:00
-- url     : https://prove2.me/submissions/a59ad09b-1a13-4cdb-b233-b40138020ac3

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_fd.hex_78.Def_D1Bound5_SmallPairLightData7RightCached_Definitions
import Definitions.hex_d2.hex_2b.Def_D1Bound5_SmallPairLightData7RightRows_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared7.sieve 24
      (PairLightPrepared7.rightCached.drop 106)
      (PairLightPrepared7.rightRows.drop 106) = true := by
  first | rfl | decide
