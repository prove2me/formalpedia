-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared46.right_prefix_001_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:29:58.305641+00:00
-- url     : https://prove2.me/submissions/a0d3f0d9-a93f-47b2-b122-4254d56562ed

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0e.hex_c7.Def_D1Bound5_SmallPairLightAdaptiveData46_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 214 through 269, each compared with its entire remaining tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 6 PairLightPrepared46.sieve 56
      (rightCached001.drop 76) (rightRows001.drop 76) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared46
end
