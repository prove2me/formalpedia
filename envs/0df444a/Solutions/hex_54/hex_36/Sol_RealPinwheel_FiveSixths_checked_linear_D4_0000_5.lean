-- Prove2me | solution 5 for RealPinwheel.FiveSixths.checked_linear_D4_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.792568+00:00
-- url     : https://prove2.me/submissions/866ad400-4acb-4938-adef-02d6f0b24fcc

import Definitions.hex_08.hex_ef.Def_RealPinwheel_FiveSixths_LinearTreeD4_0000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 69 codeFunctionD4 linearContextD4_0000 linearTreeD4_0000 = true := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
