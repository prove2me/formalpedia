-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isUnit_det_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:16:14.777403+00:00
-- url     : https://prove2.me/submissions/dd36ef57-5901-48dc-b978-cd157550e55e

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_67.hex_52.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_iterate_zero
import Theorems.hex_e9.hex_a7.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_iterate_succ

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
theorem _root_.solution (b : Basis ι R M) {Φ : M →ₛₗ[φ] M} (h : IsUnit (phiMatrix b Φ).det) :
    ∀ d, IsUnit (phiMatrix b (iterate Φ d)).det
  | 0 => by rw [phiMatrix_iterate_zero, det_one]; exact isUnit_one
  | d + 1 => by
    rw [phiMatrix_iterate_succ, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h.mul ((solution b h d).map φ)
end GroundTheory.PAdicHodge.PhiModule
