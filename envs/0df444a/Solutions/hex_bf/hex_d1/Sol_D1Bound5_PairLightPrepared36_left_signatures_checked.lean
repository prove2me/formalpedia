-- Prove2me | solution 1 for D1Bound5.PairLightPrepared36.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:28:12.729603+00:00
-- url     : https://prove2.me/submissions/2921c320-3f2d-42a2-a474-51a772858fad

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7b.hex_61.Def_D1Bound5_SmallPairLightData36LeftCached_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions
import Theorems.hex_98.hex_a1.Thm_D1Bound5_PairLightAdaptivePrepared36_left_signatures_checked

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared36.left_signatures_checked





end D1Bound5.PairLightPrepared36
end
