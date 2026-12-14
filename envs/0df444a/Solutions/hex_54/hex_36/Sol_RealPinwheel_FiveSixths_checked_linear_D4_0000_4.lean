-- Prove2me | solution 4 for RealPinwheel.FiveSixths.checked_linear_D4_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:25.531592+00:00
-- url     : https://prove2.me/submissions/6afa00b0-62ad-4fa0-ad7e-8af40739f302

import Definitions.hex_08.hex_ef.Def_RealPinwheel_FiveSixths_LinearTreeD4_0000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 69 codeFunctionD4 linearContextD4_0000 linearTreeD4_0000 = true := by
  first | rfl | decide
