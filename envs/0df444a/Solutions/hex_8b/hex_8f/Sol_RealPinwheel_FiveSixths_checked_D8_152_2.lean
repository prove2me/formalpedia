-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_152
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.783872+00:00
-- url     : https://prove2.me/submissions/300bccc3-d9cc-48f7-84f5-8126148bbed3

import Definitions.hex_cd.hex_ad.Def_RealPinwheel_FiveSixths_WitnessD8_152
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_152 j) = true ∧ (witnessD8_152 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
