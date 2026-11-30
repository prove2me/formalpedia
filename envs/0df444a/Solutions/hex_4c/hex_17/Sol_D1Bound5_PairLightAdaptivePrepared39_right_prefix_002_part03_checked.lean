-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared39.right_prefix_002_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:37:04.401588+00:00
-- url     : https://prove2.me/submissions/c276f4a4-cea4-45ec-98d6-afd6cf0d3255

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_5e.hex_1f.Def_D1Bound5_SmallPairLightData39RightRows_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 308 through 331, each checked against its complete tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 24
      (PairLightPrepared39.rightCached.drop 308)
      (PairLightPrepared39.rightRows.drop 308) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared39
end
