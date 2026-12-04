-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.mul_map_eq_mul_phiMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:47:48.622743+00:00
-- url     : https://prove2.me/submissions/b18370a6-9823-403c-a758-c1b8c4811fc1

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_3c.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_ad.hex_04.Thm_GroundTheory_PAdicHodge_PhiModule_repr_phi
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Ψ : M →ₛₗ[ψ] M} (b : Basis ι (Robba K) M) {N : Submodule (Robba K) M}
    (h : IsStable Ψ N) (bN : Basis κ (Robba K) N) :
    phiMatrix b Ψ * (Matrix.of fun i j => b.repr (bN j : M) i).map ψ =
      (Matrix.of fun i j => b.repr (bN j : M) i) * phiMatrix bN (restrict Ψ N h) := by
  ext i j
  have lhs : (phiMatrix b Ψ * (Matrix.of fun i j => b.repr (bN j : M) i).map ψ) i j =
      b.repr (Ψ (bN j : M)) i := by
    rw [repr_phi]
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have rhs : ((Matrix.of fun i j => b.repr (bN j : M) i) * phiMatrix bN (restrict Ψ N h)) i j =
      b.repr (Ψ (bN j : M)) i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, phiMatrix_apply]
    have := congrArg (fun z : N => b.repr (z : M) i) (bN.sum_repr (restrict Ψ N h (bN j)))
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, coe_restrict_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [lhs, rhs]
end GroundTheory.PAdicHodge.PhiModule
