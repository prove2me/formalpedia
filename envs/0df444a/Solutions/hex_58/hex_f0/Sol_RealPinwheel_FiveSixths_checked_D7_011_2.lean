-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_011
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.371416+00:00
-- url     : https://prove2.me/submissions/abdb86d3-0abe-4c43-aea2-14232dd54562

import Definitions.hex_ef.hex_3f.Def_RealPinwheel_FiveSixths_WitnessD7_011
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD7_011 j) = true ∧ (witnessD7_011 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
