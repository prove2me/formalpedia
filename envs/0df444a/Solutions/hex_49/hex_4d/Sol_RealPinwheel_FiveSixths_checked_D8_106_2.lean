-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_106
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:50.389287+00:00
-- url     : https://prove2.me/submissions/e456e1a6-cace-43cd-abd1-9da80c752f07

import Definitions.hex_78.hex_99.Def_RealPinwheel_FiveSixths_WitnessD8_106
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_106 j) = true ∧ (witnessD8_106 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
