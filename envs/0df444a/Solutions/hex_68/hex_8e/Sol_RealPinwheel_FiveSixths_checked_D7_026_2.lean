-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_026
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.584828+00:00
-- url     : https://prove2.me/submissions/c7c303dc-6658-48ff-bd99-2c5dc6bad378

import Definitions.hex_24.hex_73.Def_RealPinwheel_FiveSixths_WitnessD7_026
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD7_026 j) = true ∧ (witnessD7_026 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
