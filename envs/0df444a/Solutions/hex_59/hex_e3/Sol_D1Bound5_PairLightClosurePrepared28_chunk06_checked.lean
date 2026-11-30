-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared28.chunk06_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:47:24.548472+00:00
-- url     : https://prove2.me/submissions/ce3b9e3f-f8bc-470a-9425-35e3be90199f

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_1f.hex_19.Def_D1Bound5_SmallPairPureClosureData28Destinations_Definitions
import Definitions.hex_b2.hex_12.Def_D1Bound5_SmallPairPureClosureData28Vertices_Definitions
import Definitions.hex_d7.hex_af.Def_D1Bound5_SmallPairPureClosureData28_Definitions

section
namespace D1Bound5.PairLightClosurePrepared28
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 1 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 384) (destinations.drop 384) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared28
end
