-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_178
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.601241+00:00
-- url     : https://prove2.me/submissions/3cbe76da-5ce7-472d-8e4c-4ba46f152071

import Definitions.hex_59.hex_48.Def_RealPinwheel_FiveSixths_WitnessD8_178
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_178 j) = true ∧ (witnessD8_178 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
