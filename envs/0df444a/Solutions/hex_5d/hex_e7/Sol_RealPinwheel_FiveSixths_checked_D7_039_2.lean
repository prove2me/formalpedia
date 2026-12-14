-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_039
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.879483+00:00
-- url     : https://prove2.me/submissions/291364fb-4ae4-4109-abac-fa6b53852524

import Definitions.hex_da.hex_d9.Def_RealPinwheel_FiveSixths_WitnessD7_039
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD7_039 j) = true ∧ (witnessD7_039 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
