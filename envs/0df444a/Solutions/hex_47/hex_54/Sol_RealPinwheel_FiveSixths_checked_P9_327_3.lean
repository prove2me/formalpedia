-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_P9_327
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:17.7716+00:00
-- url     : https://prove2.me/submissions/f998099e-66fa-4968-a678-3f2240f51d54

import Definitions.hex_8b.hex_99.Def_RealPinwheel_FiveSixths_WitnessP9_327
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 83, witnessCheck (witnessP9_327 j) = true ∧ (witnessP9_327 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
