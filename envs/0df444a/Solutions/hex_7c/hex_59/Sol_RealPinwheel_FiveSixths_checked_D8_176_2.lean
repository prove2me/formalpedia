-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_176
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.62488+00:00
-- url     : https://prove2.me/submissions/d020eadd-19cf-473d-8a08-82831aa66457

import Definitions.hex_7e.hex_38.Def_RealPinwheel_FiveSixths_WitnessD8_176
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_176 j) = true ∧ (witnessD8_176 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
