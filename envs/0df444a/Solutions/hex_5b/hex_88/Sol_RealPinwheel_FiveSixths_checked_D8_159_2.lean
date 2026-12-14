-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_159
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:44.879481+00:00
-- url     : https://prove2.me/submissions/479631c2-3009-42e4-bcba-abee9724dd0e

import Definitions.hex_99.hex_ff.Def_RealPinwheel_FiveSixths_WitnessD8_159
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_159 j) = true ∧ (witnessD8_159 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
