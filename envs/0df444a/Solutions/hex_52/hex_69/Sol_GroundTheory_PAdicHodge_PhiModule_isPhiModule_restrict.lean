-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isPhiModule_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:03:23.920054+00:00
-- url     : https://prove2.me/submissions/51ae4ff3-a2cb-4265-8041-a9a416471262

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_cd.hex_0f.Thm_GroundTheory_PAdicHodge_PhiModule_free_of_saturated
import Theorems.hex_f8.hex_51.Thm_GroundTheory_PAdicHodge_PhiModule_finite_of_saturated
import Theorems.hex_d6.hex_7a.Thm_GroundTheory_PAdicHodge_PhiModule_free_quot_of_saturated
import Theorems.hex_32.hex_60.Thm_GroundTheory_PAdicHodge_PhiModule_exists_det_eq_mul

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
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {Φ : M →ₛₗ[φ] M} (hΦ : IsPhiModule Φ) {N : Submodule R M}
    (h : IsStable Φ N) [Module.IsTorsionFree R (M ⧸ N)] : IsPhiModule (restrict Φ N h) := by
  classical
  have := free_of_saturated N
  have := finite_of_saturated N
  have := free_quot_of_saturated N
  obtain ⟨b, hb⟩ := exists_det_eq_mul Φ N h
  rw [isPhiModule_iff_isUnit_det b, hb] at hΦ
  rw [isPhiModule_iff_isUnit_det (Module.Free.chooseBasis R N)]
  exact isUnit_of_mul_isUnit_left hΦ
end GroundTheory.PAdicHodge.PhiModule
