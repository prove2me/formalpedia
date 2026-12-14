-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_142
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.733872+00:00
-- url     : https://prove2.me/submissions/be946531-24fb-429e-9088-7bc1d27b5734

import Definitions.hex_5f.hex_2a.Def_RealPinwheel_FiveSixths_WitnessD8_142
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_142 j) = true ∧ (witnessD8_142 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
