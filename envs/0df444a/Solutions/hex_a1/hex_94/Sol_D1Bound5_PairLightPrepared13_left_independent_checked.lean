-- Prove2me | solution 1 for D1Bound5.PairLightPrepared13.left_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:45:09.206235+00:00
-- url     : https://prove2.me/submissions/71e391f9-6a50-40a9-8a25-e0d99e15448b

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_53.Def_D1Bound5_SmallPairLightAdaptiveData13_Definitions
import Definitions.hex_c3.hex_5e.Def_D1Bound5_SmallPairLightData13_Definitions_001
import Definitions.hex_d8.hex_5a.Def_D1Bound5_SmallPairLightData13_Definitions_002
import Theorems.hex_50.hex_a0.Thm_D1Bound5_PairLightAdaptivePrepared13_left_prefix_000_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared13
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 0 2 sieve leftCached leftRows = true := by
  have h001 : pairLightSelectedFloorIndependentBool 0 2 sieve
      PairLightAdaptivePrepared13.leftCached001 PairLightAdaptivePrepared13.leftRows001 = true := by
    rfl
  have h000 : pairLightSelectedFloorIndependentBool 0 2 sieve
      PairLightAdaptivePrepared13.leftCached000 PairLightAdaptivePrepared13.leftRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 0 2 sieve 248
      PairLightAdaptivePrepared13.leftCached000 PairLightAdaptivePrepared13.leftRows000
      PairLightAdaptivePrepared13.left_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared13
end
