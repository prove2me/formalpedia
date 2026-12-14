-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_058
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.699889+00:00
-- url     : https://prove2.me/submissions/948465ce-0f30-4216-8193-91fcf270deb1

import Definitions.hex_0f.hex_e2.Def_RealPinwheel_FiveSixths_WitnessD7_058
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 31, witnessCheck (witnessD7_058 j) = true ∧ (witnessD7_058 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
