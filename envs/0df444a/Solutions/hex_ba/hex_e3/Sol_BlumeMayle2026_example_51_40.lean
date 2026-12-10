-- Prove2me | solution 1 for BlumeMayle2026.example_51_40
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:45:50.184651+00:00
-- url     : https://prove2.me/submissions/3e1aabb3-9e62-4159-bf51-29632c9720ed

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib
open BlumeMayle2026
theorem solution : Jump 51 40 := by
  unfold Jump
  refine ⟨by decide +kernel, ?_⟩
  simp only [ArithmeticFunction.sigma_apply]
  decide +kernel
