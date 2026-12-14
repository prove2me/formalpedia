-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_013
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.10656+00:00
-- url     : https://prove2.me/submissions/8d268bbd-6f41-4508-88c8-9ce58c5867f2

import Definitions.hex_a2.hex_1f.Def_RealPinwheel_FiveSixths_WitnessD6_013
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 48, witnessCheck (witnessD6_013 j) = true ∧ (witnessD6_013 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
