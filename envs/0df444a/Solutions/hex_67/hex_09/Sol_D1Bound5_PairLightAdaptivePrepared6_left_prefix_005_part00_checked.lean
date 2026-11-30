-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared6.left_prefix_005_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:23:44.275914+00:00
-- url     : https://prove2.me/submissions/7134572a-b6c1-4e7a-8888-411f1f8617d5

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_db.hex_67.Def_D1Bound5_SmallPairLightData6LeftRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 469 through 505, retaining complete original tails. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 37
      (PairLightPrepared6.leftCached.drop 469)
      (PairLightPrepared6.leftRows.drop 469) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared6
end
