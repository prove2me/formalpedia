-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared18.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:29:28.606643+00:00
-- url     : https://prove2.me/submissions/635d2279-aa63-4d4b-bbbe-d8fdac4982eb

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3f.hex_26.Def_D1Bound5_SmallPairLightData18_Definitions_003
import Definitions.hex_a8.hex_ad.Def_D1Bound5_SmallPairLightData18_Definitions_004

section
namespace D1Bound5.PairLightAdaptivePrepared18
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    decide (PairLightPrepared18.rightCached.map Prod.fst = PairLightPrepared18.rightVertices) = true := by
  decide +kernel




end D1Bound5.PairLightAdaptivePrepared18
end
