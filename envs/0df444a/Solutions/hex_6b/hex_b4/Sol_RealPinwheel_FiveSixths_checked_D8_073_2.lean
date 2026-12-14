-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_073
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.917746+00:00
-- url     : https://prove2.me/submissions/e5c4da1e-28f0-416d-8ca0-4180ec271ef9

import Definitions.hex_aa.hex_66.Def_RealPinwheel_FiveSixths_WitnessD8_073
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_073 j) = true ∧ (witnessD8_073 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
