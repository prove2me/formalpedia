-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.564341+00:00
-- url     : https://prove2.me/submissions/d88eba8d-8a29-41ad-a2fa-017b2ed7005f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
import Definitions.hex_9f.hex_b1.Def_D1Bound5_SmallPairLightData24LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared24.leftCached.map Prod.fst = PairLightPrepared24.leftVertices) = true := by
  first | rfl | decide
