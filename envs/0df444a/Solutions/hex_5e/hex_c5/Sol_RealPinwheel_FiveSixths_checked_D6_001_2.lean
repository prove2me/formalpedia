-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:14.10685+00:00
-- url     : https://prove2.me/submissions/56784f23-d61c-4ed6-ac5c-bba98407028b

import Definitions.hex_15.hex_f7.Def_RealPinwheel_FiveSixths_WitnessD6_001
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD6_001 j) = true ∧ (witnessD6_001 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
