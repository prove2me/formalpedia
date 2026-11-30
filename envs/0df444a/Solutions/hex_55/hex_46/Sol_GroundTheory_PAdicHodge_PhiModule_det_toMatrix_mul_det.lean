-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.det_toMatrix_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:09:16.394891+00:00
-- url     : https://prove2.me/submissions/71f5e6b3-03b4-4105-bdbf-c43a3e139ee7

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_33.hex_e5.Thm_GroundTheory_PAdicHodge_PhiModule_toMatrix_mul_phiMatrix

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
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (b b' : Basis ι R M) (Φ : M →ₛₗ[φ] M) :
    (b.toMatrix b').det * (phiMatrix b' Φ).det = (phiMatrix b Φ).det * φ (b.toMatrix b').det := by
  rw [← det_mul, toMatrix_mul_phiMatrix, det_mul, RingHom.map_det]
  rfl
end GroundTheory.PAdicHodge.PhiModule
