-- Prove2me | solution 1 for D1Bound5.PairLightPrepared48.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:23:02.502161+00:00
-- url     : https://prove2.me/submissions/07f8cc87-6ab9-4cde-b452-421e21617f83

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_64.hex_29.Def_D1Bound5_SmallPairLightData48Left_Definitions_002
import Theorems.hex_51.hex_4e.Thm_D1Bound5_PairLightAdaptivePrepared48_left_signatures_checked

section
namespace D1Bound5.PairLightPrepared48
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared48.left_signatures_checked





end D1Bound5.PairLightPrepared48
end
