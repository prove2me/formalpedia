-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared11.right_prefix_000_part05_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:49:28.182837+00:00
-- url     : https://prove2.me/submissions/10b649f4-09c1-48ab-b96b-e72fc8bb79a9

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_fd.hex_db.Def_D1Bound5_SmallPairLightAdaptiveData11_Definitions
import Definitions.hex_b5.hex_5d.Def_D1Bound5_SmallPairLightData11Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 108 through 137, each compared with its entire remaining tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared11.sieve 30
      (rightCached000.drop 108) (rightRows000.drop 108) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared11
end
