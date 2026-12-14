-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_175
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.206769+00:00
-- url     : https://prove2.me/submissions/314af66f-5d43-4734-a656-42b859943bc3

import Definitions.hex_9a.hex_56.Def_RealPinwheel_FiveSixths_WitnessD8_175
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 18, witnessCheck (witnessD8_175 j) = true ∧ (witnessD8_175 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
