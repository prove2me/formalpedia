-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_P9_315
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:17.875012+00:00
-- url     : https://prove2.me/submissions/55e23ebb-1422-4549-8ffb-bfc6ee32d167

import Definitions.hex_c2.hex_2a.Def_RealPinwheel_FiveSixths_WitnessP9_315
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 62, witnessCheck (witnessP9_315 j) = true ∧ (witnessP9_315 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
