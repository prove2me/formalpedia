-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_184
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.514666+00:00
-- url     : https://prove2.me/submissions/b521f79d-31fb-4407-b3dc-71f6dfd4850f

import Definitions.hex_e4.hex_e8.Def_RealPinwheel_FiveSixths_WitnessD8_184
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_184 j) = true ∧ (witnessD8_184 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
