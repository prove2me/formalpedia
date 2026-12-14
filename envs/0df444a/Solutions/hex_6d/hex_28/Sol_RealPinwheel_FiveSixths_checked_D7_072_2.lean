-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.038826+00:00
-- url     : https://prove2.me/submissions/eb355bc0-457b-41ac-b444-1e5a3ca19c6d

import Definitions.hex_9d.hex_79.Def_RealPinwheel_FiveSixths_WitnessD7_072
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 64, witnessCheck (witnessD7_072 j) = true ∧ (witnessD7_072 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
