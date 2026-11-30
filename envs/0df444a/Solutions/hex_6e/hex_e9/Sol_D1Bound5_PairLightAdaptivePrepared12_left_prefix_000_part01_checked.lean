-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared12.left_prefix_000_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:22:00.942093+00:00
-- url     : https://prove2.me/submissions/184304c7-5556-48cb-a461-3312987ca25a

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_2b.hex_09.Def_D1Bound5_SmallPairLightAdaptiveData12_Definitions
import Definitions.hex_76.hex_4e.Def_D1Bound5_SmallPairLightData12_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared12
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 29 through 59; every head retains its complete original tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared12.sieve 31
      (leftCached000.drop 29) (leftRows000.drop 29) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared12
end
