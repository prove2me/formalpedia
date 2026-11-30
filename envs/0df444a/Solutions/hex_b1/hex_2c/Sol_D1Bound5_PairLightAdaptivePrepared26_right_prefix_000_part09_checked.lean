-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared26.right_prefix_000_part09_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:15:52.470231+00:00
-- url     : https://prove2.me/submissions/693bc44b-74db-4847-8106-13121dbb2967

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Heads 27 through 29 of the original first block; every full tail is retained. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached000.drop 27) (rightRows000.drop 27) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared26
end
