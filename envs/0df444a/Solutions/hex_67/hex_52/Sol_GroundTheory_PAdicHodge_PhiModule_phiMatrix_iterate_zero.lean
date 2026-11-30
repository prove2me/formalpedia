-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.phiMatrix_iterate_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:11:00.614474+00:00
-- url     : https://prove2.me/submissions/859deef0-8058-4eeb-af62-2325a7c9507c

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_3c.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_apply
import Theorems.hex_b3.hex_00.Thm_GroundTheory_PAdicHodge_PhiModule_iterate_apply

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
variable (v : UnitOrd R φ) [Nontrivial R]
variable [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (b : Basis ι R M) (Φ : M →ₛₗ[φ] M) :
    phiMatrix b (iterate Φ 0) = 1 := by
  ext i j
  simp [phiMatrix_apply, iterate_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
end GroundTheory.PAdicHodge.PhiModule
