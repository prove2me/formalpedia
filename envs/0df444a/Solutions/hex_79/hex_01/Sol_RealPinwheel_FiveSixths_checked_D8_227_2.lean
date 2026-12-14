-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_227
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.840315+00:00
-- url     : https://prove2.me/submissions/08ef4c98-87d2-4322-8f5d-2fb5aa32916d

import Definitions.hex_51.hex_f1.Def_RealPinwheel_FiveSixths_WitnessD8_227
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD8_227 j) = true ∧ (witnessD8_227 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
