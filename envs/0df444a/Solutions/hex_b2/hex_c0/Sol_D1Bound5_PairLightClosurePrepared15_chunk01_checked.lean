-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared15.chunk01_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:50:02.510644+00:00
-- url     : https://prove2.me/submissions/180871ef-f78e-49d1-a8d2-58bbdf38805f

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_c2.hex_ff.Def_D1Bound5_SmallPairPureClosureData15Destinations_Definitions
import Definitions.hex_40.hex_4a.Def_D1Bound5_SmallPairPureClosureData15Vertices_Definitions
import Definitions.hex_8f.hex_18.Def_D1Bound5_SmallPairPureClosureData15_Definitions

section
namespace D1Bound5.PairLightClosurePrepared15
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 0 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 64) (destinations.drop 64) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared15
end
