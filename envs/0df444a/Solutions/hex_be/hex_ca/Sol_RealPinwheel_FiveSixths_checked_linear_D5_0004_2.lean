-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_linear_D5_0004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:26.370476+00:00
-- url     : https://prove2.me/submissions/e0f9b51d-9b43-476c-92f8-008dd2687f43

import Definitions.hex_d6.hex_a5.Def_RealPinwheel_FiveSixths_LinearTreeD5_0004
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0004 linearTreeD5_0004 = true := by
  first | rfl | decide
