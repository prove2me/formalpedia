-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared48.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.155159+00:00
-- url     : https://prove2.me/submissions/132d4b09-ff41-4966-8465-e2e8e8236255

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b4.hex_fd.Def_D1Bound5_SmallPairLightData48Right_Definitions_001
import Definitions.hex_8e.hex_f6.Def_D1Bound5_SmallPairLightData48Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared48.rightCached.map Prod.fst = PairLightPrepared48.rightVertices) = true := by
  first | rfl | decide
