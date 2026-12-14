-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared6.left_prefix_003_part05_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:17.403869+00:00
-- url     : https://prove2.me/submissions/bb4422b9-872b-4efb-841b-af425f0701a7

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_db.hex_67.Def_D1Bound5_SmallPairLightData6LeftRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 19
      (PairLightPrepared6.leftCached.drop 299)
      (PairLightPrepared6.leftRows.drop 299) = true := by
  first | rfl | decide
