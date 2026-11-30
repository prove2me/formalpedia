-- Prove2me | solution 1 for D1Bound5.PairLightPrepared4.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:41:39.941565+00:00
-- url     : https://prove2.me/submissions/66232f8c-50f5-4913-8bac-a6910e2bfdfa

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
import Theorems.hex_02.hex_f2.Thm_D1Bound5_PairLightAdaptivePrepared4_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared4
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared4.right_signatures_checked





end D1Bound5.PairLightPrepared4
end
