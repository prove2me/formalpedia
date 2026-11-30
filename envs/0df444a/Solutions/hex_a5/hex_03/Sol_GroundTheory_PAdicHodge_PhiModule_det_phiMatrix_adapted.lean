-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.det_phiMatrix_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:14:01.901885+00:00
-- url     : https://prove2.me/submissions/5830a916-64dc-4583-aed7-e0fd950a4adf

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_a5.hex_c3.Thm_GroundTheory_PAdicHodge_PhiModule_adaptedBasis_inl
import Theorems.hex_20.hex_78.Thm_GroundTheory_PAdicHodge_PhiModule_adaptedBasis_inr
import Theorems.hex_6f.hex_98.Thm_GroundTheory_PAdicHodge_PhiModule_adaptedBasis_repr_inl
import Theorems.hex_da.hex_7d.Thm_GroundTheory_PAdicHodge_PhiModule_adaptedBasis_repr_inr
import Theorems.hex_23.hex_e6.Thm_GroundTheory_PAdicHodge_PhiModule_quotBasis_apply
import Theorems.hex_3a.hex_43.Thm_GroundTheory_PAdicHodge_PhiModule_quotBasis_repr_mk
import Theorems.hex_3c.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk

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
variable {N N' : Submodule R M} (hc : IsCompl N N') {κ κ' : Type*} [Fintype κ] [Fintype κ']
  [DecidableEq κ] [DecidableEq κ'] (bN : Basis κ R N) (bN' : Basis κ' R N')
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (Φ : M →ₛₗ[φ] M) (h : IsStable Φ N) :
    (phiMatrix (adaptedBasis hc bN bN') Φ).det =
      (phiMatrix bN (restrict Φ N h)).det * (phiMatrix (quotBasis hc bN') (quot Φ N h)).det := by
  have e : phiMatrix (adaptedBasis hc bN bN') Φ = Matrix.fromBlocks (phiMatrix bN (restrict Φ N h))
      (Matrix.of fun i j => (adaptedBasis hc bN bN').repr (Φ (bN' j)) (Sum.inl i)) 0
      (phiMatrix (quotBasis hc bN') (quot Φ N h)) := by
    ext (i | i) (j | j)
    · rw [phiMatrix_apply, adaptedBasis_inl, adaptedBasis_repr_inl, Matrix.fromBlocks_apply₁₁,
        phiMatrix_apply, ← coe_restrict_apply Φ N h, Submodule.projectionOnto_apply_left]
    · rw [phiMatrix_apply, adaptedBasis_inr, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    · rw [phiMatrix_apply, adaptedBasis_inl, adaptedBasis_repr_inr, Matrix.fromBlocks_apply₂₁,
        ← coe_restrict_apply Φ N h, Submodule.projectionOnto_apply_right]
      simp
    · rw [phiMatrix_apply, adaptedBasis_inr, adaptedBasis_repr_inr, Matrix.fromBlocks_apply₂₂,
        phiMatrix_apply, quotBasis_apply, quot_mk, quotBasis_repr_mk]
  rw [e, Matrix.det_fromBlocks_zero₂₁]
end GroundTheory.PAdicHodge.PhiModule
