-- Prove2me | solution 1 for D1Bound5.PairLightPrepared39.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:38:50.840232+00:00
-- url     : https://prove2.me/submissions/ba7abdbe-a2c7-4fef-9ca3-dbbecc6e164e

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
import Theorems.hex_f3.hex_18.Thm_D1Bound5_PairLightAdaptivePrepared39_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared39.right_signatures_checked





end D1Bound5.PairLightPrepared39
end
