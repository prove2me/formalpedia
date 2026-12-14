-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_165
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.84017+00:00
-- url     : https://prove2.me/submissions/ff3acbb9-6280-49e6-86f0-af5a99b5caca

import Definitions.hex_3a.hex_9d.Def_RealPinwheel_FiveSixths_WitnessD8_165
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_165 j) = true ∧ (witnessD8_165 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
