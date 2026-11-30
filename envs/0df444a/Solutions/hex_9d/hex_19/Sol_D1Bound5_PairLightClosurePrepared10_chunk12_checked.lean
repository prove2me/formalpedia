-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared10.chunk12_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:34:20.079546+00:00
-- url     : https://prove2.me/submissions/2986d09e-3b2c-4aaf-89ac-d66ecb551a6a

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_67.hex_67.Def_D1Bound5_SmallPairPureClosureData10Destinations_Definitions
import Definitions.hex_9a.hex_6f.Def_D1Bound5_SmallPairPureClosureData10Vertices_Definitions
import Definitions.hex_5e.hex_78.Def_D1Bound5_SmallPairPureClosureData10_Definitions

section
namespace D1Bound5.PairLightClosurePrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 768) (destinations.drop 768) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared10
end
