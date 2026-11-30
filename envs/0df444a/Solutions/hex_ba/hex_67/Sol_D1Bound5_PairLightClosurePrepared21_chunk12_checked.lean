-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared21.chunk12_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:18:42.001122+00:00
-- url     : https://prove2.me/submissions/1a78666c-8caf-472e-9d0d-5b53423af996

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_25.hex_7c.Def_D1Bound5_SmallPairPureClosureData21Destinations_Definitions
import Definitions.hex_a4.hex_df.Def_D1Bound5_SmallPairPureClosureData21Vertices_Definitions
import Definitions.hex_3e.hex_ff.Def_D1Bound5_SmallPairPureClosureData21_Definitions

section
namespace D1Bound5.PairLightClosurePrepared21
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 1 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 768) (destinations.drop 768) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared21
end
