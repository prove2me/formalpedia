-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared6.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:18:44.46038+00:00
-- url     : https://prove2.me/submissions/618d76b0-8747-4ae2-8e8d-e3df85fdf93e

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_46.hex_ae.Def_D1Bound5_SmallPairLightData6RightCached_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared6
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem _root_.solution :
    (PairLightPrepared6.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared6.sieve x.1)) = true := by
  decide +kernel


end D1Bound5.PairLightAdaptivePrepared6
end
