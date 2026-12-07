-- Prove2me | solution 2 for GlobalTheory.ZetaProd.zeta_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:25:55.237867+00:00
-- url     : https://prove2.me/submissions/0260f866-a760-45bd-85ba-e37c859538f4

import Mathlib
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory
open GlobalTheory.ZetaProd
theorem solution (l : ℕ) : 0 ≤ ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l := by 
  exact tsum_nonneg fun m => by positivity
