-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.phi_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:54.691148+00:00
-- url     : https://prove2.me/submissions/d6c8c4bb-8185-4d7f-bc8a-a413c7c787e5

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_83.hex_98.Thm_GroundTheory_PAdicHodge_FrobeniusLift_phi_single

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
theorem _root_.solution (c : K) : F.phi (Robba.single 0 c) = Robba.single 0 (F.σ c) := by
  rw [phi_single, zpow_zero, Units.val_one, mul_one]
end GroundTheory.PAdicHodge.FrobeniusLift
