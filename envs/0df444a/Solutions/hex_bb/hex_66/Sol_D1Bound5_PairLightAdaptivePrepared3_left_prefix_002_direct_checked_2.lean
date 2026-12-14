-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared3.left_prefix_002_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:33.266655+00:00
-- url     : https://prove2.me/submissions/5671699a-6934-4b2c-9899-61d88833c26d

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_36.hex_37.Def_D1Bound5_SmallPairLightData3LeftRows_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_56.hex_8f.Def_D1Bound5_SmallPairLightData3Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 102
      (PairLightPrepared3.leftCached.drop 311) (PairLightPrepared3.leftRows.drop 311) = true := by
  first | rfl | decide
