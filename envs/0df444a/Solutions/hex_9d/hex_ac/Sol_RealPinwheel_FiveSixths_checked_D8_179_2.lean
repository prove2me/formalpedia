-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_179
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.527281+00:00
-- url     : https://prove2.me/submissions/be354c6f-9c3d-4845-80cb-ce0d792a3898

import Definitions.hex_6c.hex_56.Def_RealPinwheel_FiveSixths_WitnessD8_179
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_179 j) = true ∧ (witnessD8_179 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
