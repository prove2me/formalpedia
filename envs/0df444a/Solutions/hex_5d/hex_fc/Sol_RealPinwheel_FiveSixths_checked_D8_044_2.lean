-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:58.857081+00:00
-- url     : https://prove2.me/submissions/bd53ab96-a605-4b43-b098-ace7855728af

import Definitions.hex_18.hex_10.Def_RealPinwheel_FiveSixths_WitnessD8_044
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_044 j) = true ∧ (witnessD8_044 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
