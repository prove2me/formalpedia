-- Prove2me | solution 1 for D1Bound5.PairLightPrepared35.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:24:29.470991+00:00
-- url     : https://prove2.me/submissions/8e9fdfd9-d9b6-4312-b937-2a6c0ad8d4fe

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001
import Definitions.hex_e3.hex_c8.Def_D1Bound5_SmallPairLightData35Right_Definitions_002
import Theorems.hex_f1.hex_6d.Thm_D1Bound5_PairLightAdaptivePrepared35_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared35
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared35.right_signatures_checked





end D1Bound5.PairLightPrepared35
end
