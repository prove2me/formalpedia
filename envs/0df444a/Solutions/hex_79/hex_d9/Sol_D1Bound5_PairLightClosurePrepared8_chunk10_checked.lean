-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared8.chunk10_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:53:53.951334+00:00
-- url     : https://prove2.me/submissions/fc342944-f37c-40c1-8a3d-f1814dee4594

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_b1.hex_69.Def_D1Bound5_SmallPairPureClosureData8Destinations_Definitions
import Definitions.hex_9f.hex_19.Def_D1Bound5_SmallPairPureClosureData8Vertices_Definitions
import Definitions.hex_11.hex_16.Def_D1Bound5_SmallPairPureClosureData8_Definitions

section
namespace D1Bound5.PairLightClosurePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 640) (destinations.drop 640) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared8
end
