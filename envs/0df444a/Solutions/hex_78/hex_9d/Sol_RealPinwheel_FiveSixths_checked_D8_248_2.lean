-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_248
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.469783+00:00
-- url     : https://prove2.me/submissions/5463e9c1-f25d-431d-bbcd-6a68687b30e9

import Definitions.hex_e9.hex_c7.Def_RealPinwheel_FiveSixths_WitnessD8_248
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 41, witnessCheck (witnessD8_248 j) = true ∧ (witnessD8_248 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
