-- Prove2me | solution 1 for D1Bound5.PairLightPrepared5.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:16:06.639721+00:00
-- url     : https://prove2.me/submissions/78284517-1541-444c-9562-8a0272483191

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
import Theorems.hex_ec.hex_c7.Thm_D1Bound5_PairLightAdaptivePrepared5_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared5.right_signatures_checked





end D1Bound5.PairLightPrepared5
end
