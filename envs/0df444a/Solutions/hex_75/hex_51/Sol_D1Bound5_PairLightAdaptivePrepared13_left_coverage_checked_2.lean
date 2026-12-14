-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared13.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:37:58.14367+00:00
-- url     : https://prove2.me/submissions/a6e4577c-d82a-4c88-b22f-c6b8956f9a7f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c3.hex_5e.Def_D1Bound5_SmallPairLightData13_Definitions_001
import Definitions.hex_d8.hex_5a.Def_D1Bound5_SmallPairLightData13_Definitions_002
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared13.leftCached.map Prod.fst = PairLightPrepared13.leftVertices) = true := by
  first | rfl | decide
