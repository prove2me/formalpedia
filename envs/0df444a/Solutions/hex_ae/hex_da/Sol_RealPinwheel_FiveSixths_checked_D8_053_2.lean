-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_053
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:58.174856+00:00
-- url     : https://prove2.me/submissions/b471d4e8-dd28-44bd-b46e-5081ad360a27

import Definitions.hex_58.hex_08.Def_RealPinwheel_FiveSixths_WitnessD8_053
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_053 j) = true ∧ (witnessD8_053 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
