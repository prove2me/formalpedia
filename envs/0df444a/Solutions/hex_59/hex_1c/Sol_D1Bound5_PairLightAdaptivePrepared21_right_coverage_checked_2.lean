-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared21.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.603421+00:00
-- url     : https://prove2.me/submissions/5ad24d8d-40c8-43d6-acfa-4ac5cb11eed6

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3d.hex_c3.Def_D1Bound5_SmallPairLightData21RightCached_Definitions
import Definitions.hex_25.hex_d4.Def_D1Bound5_SmallPairLightData21RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared21.rightCached.map Prod.fst = PairLightPrepared21.rightVertices) = true := by
  first | rfl | decide
