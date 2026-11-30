-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared5.right_prefix_001_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:19:32.075382+00:00
-- url     : https://prove2.me/submissions/1b54467d-a3a1-4c29-909d-c29348258de8

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_6b.hex_24.Def_D1Bound5_SmallPairLightData5RightRows_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 106 through 129, each checked against its complete tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 24
      (PairLightPrepared5.rightCached.drop 106)
      (PairLightPrepared5.rightRows.drop 106) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared5
end
