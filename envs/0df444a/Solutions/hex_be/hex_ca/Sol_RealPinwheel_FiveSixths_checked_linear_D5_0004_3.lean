-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_linear_D5_0004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.657636+00:00
-- url     : https://prove2.me/submissions/bb99d1a6-0091-48f0-97a9-4488516fdcc6

import Definitions.hex_d6.hex_a5.Def_RealPinwheel_FiveSixths_LinearTreeD5_0004
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0004 linearTreeD5_0004 = true := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
