-- Prove2me | solution 1 for D1Bound5.PairLightPrepared19.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:30:51.986744+00:00
-- url     : https://prove2.me/submissions/0a19d053-11c1-4bc3-8a17-1b0a8b25efd2

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
import Theorems.hex_a5.hex_bb.Thm_D1Bound5_PairLightAdaptivePrepared19_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared19.right_signatures_checked





end D1Bound5.PairLightPrepared19
end
