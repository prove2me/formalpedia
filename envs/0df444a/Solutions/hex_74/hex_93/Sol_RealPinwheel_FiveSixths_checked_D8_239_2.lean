-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_239
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.876917+00:00
-- url     : https://prove2.me/submissions/d8ab34b5-dee7-4b87-878e-0678c6020816

import Definitions.hex_c9.hex_e7.Def_RealPinwheel_FiveSixths_WitnessD8_239
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 35, witnessCheck (witnessD8_239 j) = true ∧ (witnessD8_239 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
