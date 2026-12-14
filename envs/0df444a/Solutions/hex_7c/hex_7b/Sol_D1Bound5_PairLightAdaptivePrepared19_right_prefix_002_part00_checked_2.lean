-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.right_prefix_002_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:37.730963+00:00
-- url     : https://prove2.me/submissions/59f521c2-089d-4eda-abb7-73ff066f0f7d

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_a6.hex_f1.Def_D1Bound5_SmallPairLightData19RightRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 24
      (PairLightPrepared19.rightCached.drop 248)
      (PairLightPrepared19.rightRows.drop 248) = true := by
  first | rfl | decide
