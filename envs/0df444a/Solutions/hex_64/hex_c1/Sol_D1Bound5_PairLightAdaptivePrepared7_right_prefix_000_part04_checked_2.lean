-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.right_prefix_000_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:24.32854+00:00
-- url     : https://prove2.me/submissions/5009a4d8-d05b-491d-85de-aa2632f0f019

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
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared7.sieve 12
      (PairLightPrepared7.rightCached.drop 48)
      (PairLightPrepared7.rightRows.drop 48) = true := by
  first | rfl | decide
