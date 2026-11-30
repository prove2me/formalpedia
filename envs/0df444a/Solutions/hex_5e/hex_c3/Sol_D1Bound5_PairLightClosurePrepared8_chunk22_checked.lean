-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared8.chunk22_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:35:47.384154+00:00
-- url     : https://prove2.me/submissions/2eb0acb3-2b28-4244-823a-1baafedd0686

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
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 29
      (witnesses.drop 1408) (destinations.drop 1408) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared8
end
