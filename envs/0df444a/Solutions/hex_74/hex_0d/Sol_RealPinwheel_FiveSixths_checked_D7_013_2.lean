-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_013
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.271005+00:00
-- url     : https://prove2.me/submissions/44e1602e-5c9e-4ffd-a4e4-68723f689f0a

import Definitions.hex_48.hex_fd.Def_RealPinwheel_FiveSixths_WitnessD7_013
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD7_013 j) = true ∧ (witnessD7_013 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
