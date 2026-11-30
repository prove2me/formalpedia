-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.free_subquot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:56.881811+00:00
-- url     : https://prove2.me/submissions/ddbe6874-c138-45ac-8300-66fa1c446dbb

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_f8.hex_51.Thm_GroundTheory_PAdicHodge_PhiModule_finite_of_saturated
import Theorems.hex_ce.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_isTorsionFree_subquot
import Theorems.hex_a6.hex_9d.Thm_GroundTheory_PAdicHodge_free_quotient_of_isTorsionFree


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
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Φ : M →ₛₗ[φ] M} {N N' : Submodule R M}
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
    [Module.IsTorsionFree R (M ⧸ N)] [Module.IsTorsionFree R (M ⧸ N')] :
    Module.Free R (N' ⧸ inSub N N') := by
  have := finite_of_saturated N'
  have := isTorsionFree_subquot (N := N) (N' := N')
  exact free_quotient_of_isTorsionFree _
end GroundTheory.PAdicHodge.PhiModule
