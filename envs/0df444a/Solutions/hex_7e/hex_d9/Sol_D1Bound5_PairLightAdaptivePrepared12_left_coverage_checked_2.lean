-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared12.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.549511+00:00
-- url     : https://prove2.me/submissions/9c636ec8-885b-470e-a112-7d9965ad2803

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_76.hex_4e.Def_D1Bound5_SmallPairLightData12_Definitions_001
import Definitions.hex_b2.hex_1a.Def_D1Bound5_SmallPairLightData12_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared12.leftCached.map Prod.fst = PairLightPrepared12.leftVertices) = true := by
  first | rfl | decide
