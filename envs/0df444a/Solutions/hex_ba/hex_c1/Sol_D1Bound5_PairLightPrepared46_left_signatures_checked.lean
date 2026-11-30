-- Prove2me | solution 1 for D1Bound5.PairLightPrepared46.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:37:41.850587+00:00
-- url     : https://prove2.me/submissions/d3967448-aa46-443c-bf68-592e418a1f74

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_be.hex_0a.Def_D1Bound5_SmallPairLightData46Left_Definitions_002
import Theorems.hex_af.hex_a5.Thm_D1Bound5_PairLightAdaptivePrepared46_left_signatures_checked

section
namespace D1Bound5.PairLightPrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared46.left_signatures_checked





end D1Bound5.PairLightPrepared46
end
