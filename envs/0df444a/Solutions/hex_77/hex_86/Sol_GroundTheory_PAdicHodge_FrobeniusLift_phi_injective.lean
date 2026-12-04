-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.phi_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:13:32.633171+00:00
-- url     : https://prove2.me/submissions/3b7cbb63-3633-479f-9f0d-f29bf6a8bd6c

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_8c.hex_06.Thm_GroundTheory_PAdicHodge_FrobeniusLift_phiSeq_ne_zero
import Theorems.hex_ea.hex_14.Thm_GroundTheory_PAdicHodge_FrobeniusLift_eventually_phi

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
theorem _root_.solution : Function.Injective F.phi := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hf0 : f.coeff ≠ 0 := fun h => hne (Robba.ext h)
  obtain ⟨ρ, h⟩ := (eventually_phi (F := F) f).exists
  exact phiSeq_ne_zero h.1 h.2.1 h.2.2.1 hf0 (congrArg Robba.coeff hf)
end GroundTheory.PAdicHodge.FrobeniusLift
