-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_026
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.145665+00:00
-- url     : https://prove2.me/submissions/dc07298b-cfb8-498f-9b77-def9a1b0a769

import Definitions.hex_38.hex_24.Def_RealPinwheel_FiveSixths_WitnessD8_026
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_026 j) = true ∧ (witnessD8_026 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
