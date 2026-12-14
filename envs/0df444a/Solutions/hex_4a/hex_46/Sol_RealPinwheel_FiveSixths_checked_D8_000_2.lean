-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.799078+00:00
-- url     : https://prove2.me/submissions/3b262d85-f469-48a4-9843-3c44fa046b7d

import Definitions.hex_d5.hex_21.Def_RealPinwheel_FiveSixths_WitnessD8_000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 1, witnessCheck (witnessD8_000 j) = true ∧ (witnessD8_000 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
