-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_234
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:17.251821+00:00
-- url     : https://prove2.me/submissions/101e8105-bfad-4ece-be93-dbb41048a7e2

import Definitions.hex_2a.hex_a6.Def_RealPinwheel_FiveSixths_WitnessD8_234
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 33, witnessCheck (witnessD8_234 j) = true ∧ (witnessD8_234 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
