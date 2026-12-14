-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_099
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.137977+00:00
-- url     : https://prove2.me/submissions/26bb79cd-d68e-4683-a5f0-a3cc43f5134f

import Definitions.hex_3e.hex_bf.Def_RealPinwheel_FiveSixths_WitnessD8_099
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_099 j) = true ∧ (witnessD8_099 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
