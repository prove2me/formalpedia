-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_149
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.363768+00:00
-- url     : https://prove2.me/submissions/def7768d-e659-49ca-b709-d0d11173b25f

import Definitions.hex_95.hex_78.Def_RealPinwheel_FiveSixths_WitnessD8_149
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_149 j) = true ∧ (witnessD8_149 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
