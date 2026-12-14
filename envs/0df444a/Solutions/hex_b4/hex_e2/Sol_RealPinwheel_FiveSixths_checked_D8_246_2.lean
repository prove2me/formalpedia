-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_246
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.512848+00:00
-- url     : https://prove2.me/submissions/afb74b37-71fa-451e-8069-ec06b0757eab

import Definitions.hex_b2.hex_e8.Def_RealPinwheel_FiveSixths_WitnessD8_246
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 51, witnessCheck (witnessD8_246 j) = true ∧ (witnessD8_246 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
