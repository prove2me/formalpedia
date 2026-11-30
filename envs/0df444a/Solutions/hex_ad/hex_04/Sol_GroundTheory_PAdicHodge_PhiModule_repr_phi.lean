-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.repr_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:18.424586+00:00
-- url     : https://prove2.me/submissions/29e8813a-2b84-402a-8e30-8c42ff823875

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_3c.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_apply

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
theorem _root_.solution (b : Basis ι R M) (Φ : M →ₛₗ[φ] M) (x : M) :
    ⇑(b.repr (Φ x)) = (phiMatrix b Φ).mulVec (fun j => φ (b.repr x j)) := by
  conv_lhs => rw [← b.sum_repr x]
  funext i
  simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, Finset.sum_apply, Finsupp.coe_finsetSum,
    Finsupp.smul_apply, smul_eq_mul, mulVec, dotProduct, phiMatrix_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
end GroundTheory.PAdicHodge.PhiModule
