-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.566605+00:00
-- url     : https://prove2.me/submissions/cd9bb06c-3fc6-4d74-9bca-089ec24ed582

import Definitions.hex_3e.hex_c1.Def_RealPinwheel_FiveSixths_WitnessD8_023
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_023 j) = true ∧ (witnessD8_023 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
