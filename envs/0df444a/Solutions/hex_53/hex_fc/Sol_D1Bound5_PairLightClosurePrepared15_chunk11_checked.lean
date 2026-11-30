-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared15.chunk11_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:29:35.965361+00:00
-- url     : https://prove2.me/submissions/774ff23f-9702-467e-a2a7-2a04eb04877d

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
      (witnesses.drop 704) (destinations.drop 704) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared15
end
