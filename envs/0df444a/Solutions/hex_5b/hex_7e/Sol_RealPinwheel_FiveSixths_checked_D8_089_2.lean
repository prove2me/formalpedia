-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_089
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.852173+00:00
-- url     : https://prove2.me/submissions/8a6b9caa-aa17-4081-b799-809337c2a542

import Definitions.hex_21.hex_d4.Def_RealPinwheel_FiveSixths_WitnessD8_089
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_089 j) = true ∧ (witnessD8_089 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
