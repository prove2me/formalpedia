-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_067
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.670003+00:00
-- url     : https://prove2.me/submissions/68671a3c-b709-46de-90a5-50142b2b55aa

import Definitions.hex_1b.hex_08.Def_RealPinwheel_FiveSixths_WitnessD7_067
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 42, witnessCheck (witnessD7_067 j) = true ∧ (witnessD7_067 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
