-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared35.right_prefix_001_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:37:45.508092+00:00
-- url     : https://prove2.me/submissions/ff4e8322-1b72-4fe0-a1ac-0ffcefca045f

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_47.hex_e4.Def_D1Bound5_SmallPairLightAdaptiveData35_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared35
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 179 through 241; each retains its entire original tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared35.sieve 63
      (rightCached001.drop 47) (rightRows001.drop 47) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared35
end
