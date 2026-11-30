-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared14.right_parallel_002_part14_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:45:34.543856+00:00
-- url     : https://prove2.me/submissions/8c2f1196-915c-4976-be7e-4c8edb9279da

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_12.hex_f0.Def_D1Bound5_SmallPairLightData14RightCached_Definitions
import Definitions.hex_da.hex_3c.Def_D1Bound5_SmallPairLightData14RightRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 370 through 381, with every original tail comparison. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.rightCached.drop 370) (PairLightPrepared14.rightRows.drop 370) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared14
end
