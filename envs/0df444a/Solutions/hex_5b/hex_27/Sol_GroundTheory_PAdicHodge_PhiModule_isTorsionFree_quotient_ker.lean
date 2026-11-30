-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isTorsionFree_quotient_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:57.777419+00:00
-- url     : https://prove2.me/submissions/e04f6f68-d348-4c97-a4a9-dd73db6ce0d3

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_fe.hex_ac.Thm_GroundTheory_PAdicHodge_saturation_eq_self_iff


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
variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
variable {f : M →ₗ[R] M₂} {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂}
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution [IsDomain R] [Module.IsTorsionFree R M₂] (f : M →ₗ[R] M₂) :
    Module.IsTorsionFree R (M ⧸ LinearMap.ker f) :=
  (saturation_eq_self_iff (N := LinearMap.ker f)).1 (le_antisymm (fun x ⟨r, hr, hx⟩ => by
    rw [LinearMap.mem_ker, map_smul] at hx
    rw [LinearMap.mem_ker]
    exact (smul_eq_zero.1 hx).resolve_left hr) (le_saturation _))
end GroundTheory.PAdicHodge.PhiModule
