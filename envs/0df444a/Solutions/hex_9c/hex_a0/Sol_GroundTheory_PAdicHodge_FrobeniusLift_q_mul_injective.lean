-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.q_mul_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:35:54.964858+00:00
-- url     : https://prove2.me/submissions/78375df3-69e2-4cdb-a5c0-f6c96cbc80d9

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution : Function.Injective fun n : ℤ => (F.q : ℤ) * n := fun a b h => by
  have : (F.q : ℤ) ≠ 0 := by exact_mod_cast F.q_pos.ne'
  exact mul_left_cancel₀ this h
end GroundTheory.PAdicHodge.FrobeniusLift
