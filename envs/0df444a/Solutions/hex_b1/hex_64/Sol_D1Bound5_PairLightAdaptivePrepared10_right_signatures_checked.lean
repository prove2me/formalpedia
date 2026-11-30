-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared10.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:57:16.05566+00:00
-- url     : https://prove2.me/submissions/14dde473-9bb6-43a3-80a5-f1a4a9adb81b

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8a.hex_db.Def_D1Bound5_SmallPairLightData10RightCached_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared10
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem _root_.solution :
    (PairLightPrepared10.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared10.sieve x.1)) = true := by
  decide +kernel


end D1Bound5.PairLightAdaptivePrepared10
end
