-- Prove2me | solution 1 for D1Bound5.PairLightPrepared18.left_independent_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:23:15.315049+00:00
-- url     : https://prove2.me/submissions/bc1b2bdf-f088-4802-8e19-50c79fb22ce1

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_13.hex_91.Def_D1Bound5_SmallPairLightAdaptiveData18_Definitions
import Definitions.hex_f0.hex_44.Def_D1Bound5_SmallPairLightData18_Definitions_001
import Definitions.hex_11.hex_67.Def_D1Bound5_SmallPairLightData18_Definitions_002
import Definitions.hex_3f.hex_26.Def_D1Bound5_SmallPairLightData18_Definitions_003
import Theorems.hex_9f.hex_98.Thm_D1Bound5_PairLightAdaptivePrepared18_left_prefix_000_checked
import Theorems.hex_f0.hex_0b.Thm_D1Bound5_pairLightSelectedFloorIndependentBool_of_prefix_drop

section
namespace D1Bound5.PairLightPrepared18
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.solution :
    pairLightSelectedFloorIndependentBool 1 1 sieve leftCached leftRows = true := by
  have h001 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared18.leftCached001 PairLightAdaptivePrepared18.leftRows001 = true := by
    rfl
  have h000 : pairLightSelectedFloorIndependentBool 1 1 sieve
      PairLightAdaptivePrepared18.leftCached000 PairLightAdaptivePrepared18.leftRows000 = true :=
    pairLightSelectedFloorIndependentBool_of_prefix_drop 1 1 sieve 262
      PairLightAdaptivePrepared18.leftCached000 PairLightAdaptivePrepared18.leftRows000
      PairLightAdaptivePrepared18.left_prefix_000_checked h001
  exact h000



end D1Bound5.PairLightPrepared18
end
