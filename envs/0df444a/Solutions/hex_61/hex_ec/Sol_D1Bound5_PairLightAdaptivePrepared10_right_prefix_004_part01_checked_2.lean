-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared10.right_prefix_004_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:42.113913+00:00
-- url     : https://prove2.me/submissions/2cafa117-6564-4d15-b611-b44993606f0c

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8a.hex_db.Def_D1Bound5_SmallPairLightData10RightCached_Definitions
import Definitions.hex_44.hex_3e.Def_D1Bound5_SmallPairLightData10RightRows_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 45
      (PairLightPrepared10.rightCached.drop 441)
      (PairLightPrepared10.rightRows.drop 441) = true := by
  first | rfl | decide
