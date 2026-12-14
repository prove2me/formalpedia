-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_064
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.791633+00:00
-- url     : https://prove2.me/submissions/f90e766b-727a-4b48-8ecd-35aabdd2a11f

import Definitions.hex_64.hex_5e.Def_RealPinwheel_FiveSixths_WitnessD8_064
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_064 j) = true ∧ (witnessD8_064 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
