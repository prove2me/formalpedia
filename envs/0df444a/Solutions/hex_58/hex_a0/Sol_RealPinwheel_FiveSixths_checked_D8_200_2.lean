-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_200
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.34414+00:00
-- url     : https://prove2.me/submissions/69c7a694-3994-4540-a33d-abcfbe193d9d

import Definitions.hex_29.hex_88.Def_RealPinwheel_FiveSixths_WitnessD8_200
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD8_200 j) = true ∧ (witnessD8_200 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
