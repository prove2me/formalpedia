-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared1.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:27:31.154688+00:00
-- url     : https://prove2.me/submissions/0750bd17-ca25-4cb2-a204-458266e1eae9

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001
import Definitions.hex_76.hex_03.Def_D1Bound5_SmallPairLightData1Left_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared1
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (PairLightPrepared1.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared1.sieve x.1)) = true := by
  decide +kernel






end D1Bound5.PairLightAdaptivePrepared1
end
