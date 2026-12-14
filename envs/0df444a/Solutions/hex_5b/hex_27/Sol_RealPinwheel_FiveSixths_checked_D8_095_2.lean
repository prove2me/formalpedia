-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_095
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.54985+00:00
-- url     : https://prove2.me/submissions/814333e2-345b-4386-9390-71fa696797bf

import Definitions.hex_b3.hex_a0.Def_RealPinwheel_FiveSixths_WitnessD8_095
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_095 j) = true ∧ (witnessD8_095 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
