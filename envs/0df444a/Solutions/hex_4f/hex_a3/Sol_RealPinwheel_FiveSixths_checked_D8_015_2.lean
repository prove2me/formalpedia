-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_015
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.63655+00:00
-- url     : https://prove2.me/submissions/a84baba7-e5a6-4d89-a3fe-a93499d1ebba

import Definitions.hex_7c.hex_35.Def_RealPinwheel_FiveSixths_WitnessD8_015
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_015 j) = true ∧ (witnessD8_015 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
