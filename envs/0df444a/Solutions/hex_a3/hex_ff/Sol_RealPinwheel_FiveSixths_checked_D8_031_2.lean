-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_031
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.152139+00:00
-- url     : https://prove2.me/submissions/415ec010-472b-4dcd-bee0-720f02e51994

import Definitions.hex_8a.hex_43.Def_RealPinwheel_FiveSixths_WitnessD8_031
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_031 j) = true ∧ (witnessD8_031 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
