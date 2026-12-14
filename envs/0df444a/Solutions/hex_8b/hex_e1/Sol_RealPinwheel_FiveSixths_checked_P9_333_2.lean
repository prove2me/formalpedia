-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_P9_333
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:27.643814+00:00
-- url     : https://prove2.me/submissions/10d9afdd-99dd-4cba-85dc-b805d0ae973d

import Definitions.hex_b4.hex_df.Def_RealPinwheel_FiveSixths_WitnessP9_333
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 105, witnessCheck (witnessP9_333 j) = true ∧ (witnessP9_333 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
