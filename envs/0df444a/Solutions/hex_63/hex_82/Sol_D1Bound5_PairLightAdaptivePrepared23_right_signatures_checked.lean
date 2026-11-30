-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared23.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:09:42.857822+00:00
-- url     : https://prove2.me/submissions/2744066b-688d-414f-9216-b07a6227ee5f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem _root_.solution :
    (PairLightPrepared23.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared23.sieve x.1)) = true := by
  decide +kernel


end D1Bound5.PairLightAdaptivePrepared23
end
