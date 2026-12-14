-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared38.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.698989+00:00
-- url     : https://prove2.me/submissions/a2c8aa0b-efa2-4a97-87f8-456b146229a7

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d4.hex_c6.Def_D1Bound5_SmallPairLightData38_Definitions_001
import Definitions.hex_e7.hex_fd.Def_D1Bound5_SmallPairLightData38_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared38.leftCached.map Prod.fst = PairLightPrepared38.leftVertices) = true := by
  first | rfl | decide
