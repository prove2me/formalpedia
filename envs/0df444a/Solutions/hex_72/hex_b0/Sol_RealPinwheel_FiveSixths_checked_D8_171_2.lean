-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_171
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.160437+00:00
-- url     : https://prove2.me/submissions/0d924496-166e-4c4a-bdde-d25e4f2852a7

import Definitions.hex_e9.hex_7c.Def_RealPinwheel_FiveSixths_WitnessD8_171
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 18, witnessCheck (witnessD8_171 j) = true ∧ (witnessD8_171 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
