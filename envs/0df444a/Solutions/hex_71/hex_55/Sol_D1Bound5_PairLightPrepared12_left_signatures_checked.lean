-- Prove2me | solution 1 for D1Bound5.PairLightPrepared12.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:16:31.311104+00:00
-- url     : https://prove2.me/submissions/1bced59d-a3c5-4e15-bdc5-f81b854df8f9

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_76.hex_4e.Def_D1Bound5_SmallPairLightData12_Definitions_001
import Definitions.hex_b2.hex_1a.Def_D1Bound5_SmallPairLightData12_Definitions_002
import Theorems.hex_a0.hex_73.Thm_D1Bound5_PairLightAdaptivePrepared12_left_signatures_checked

section
namespace D1Bound5.PairLightPrepared12
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared12.left_signatures_checked





end D1Bound5.PairLightPrepared12
end
