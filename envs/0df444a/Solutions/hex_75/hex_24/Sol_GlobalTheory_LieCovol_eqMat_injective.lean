-- Prove2me | solution 1 for GlobalTheory.LieCovol.eqMat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:43.074931+00:00
-- url     : https://prove2.me/submissions/b1b94070-e7ba-4660-8af0-013535675514

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_LieCovol_det_upUni
import Theorems.hex_46.hex_1f.Thm_GlobalTheory_LieCovol_det_conjMat
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_LieCovol_conjMat_mulVec
import Theorems.hex_b1.hex_5d.Thm_GlobalTheory_LieCovol_mem_lieU_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
variable {Z U : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N × Fin N)}
namespace GlobalTheory.LieCovol
theorem _root_.solution (hU : IsUpUni U) (hR : ∀ q ∈ R, q.1 < q.2)
    (hc : ∀ x, x ∈ lieU Z ↔ ∀ i j, (i, j) ∉ R → (U * x * U⁻¹) i j = 0) :
    Function.Injective (eqMat Z (coRoots R)).mulVec := by
  intro v w hvw
  have h0 : eqMat Z (coRoots R) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  rw [← sub_eq_zero]
  set u := v - w with hu
  let x : Matrix (Fin N) (Fin N) K := fun i j => if h : (i, j) ∈ coRoots R then u ⟨(i, j), h⟩ else 0
  have hxs : StrUp x := by
    intro i j hji
    simp only [x]
    rw [dif_neg]
    intro hm
    simp only [coRoots, Finset.mem_filter] at hm
    exact absurd hm.2.1 (not_lt.2 hji)
  have hxR : (fun q : R => x q.1.1 q.1.2) = 0 := by
    funext q
    simp only [x, Pi.zero_apply]
    rw [dif_neg]
    intro hm
    simp only [coRoots, Finset.mem_filter] at hm
    exact hm.2.2 q.2
  have hxC : (fun q : coRoots R => x q.1.1 q.1.2) = u := by
    funext q
    simp only [x]
    rw [dif_pos q.2]
  have hmem : x ∈ lieU Z := by
    rw [mem_lieU_iff hR hxs, hxR, hxC, Matrix.mulVec_zero, zero_add]
    exact h0
  have hsupp := (hc x).1 hmem
  have hconj := conjMat_mulVec hU hsupp
  rw [hxR] at hconj
  have hy : (fun q : R => (U * x * U⁻¹) q.1.1 q.1.2) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (by rw [det_conjMat hU R]; exact one_ne_zero) hconj
  have hall : U * x * U⁻¹ = 0 := by
    ext i j
    by_cases hij : (i, j) ∈ R
    · exact congrFun hy ⟨(i, j), hij⟩
    · exact hsupp i j hij
  have hUu : IsUnit U.det := by rw [det_upUni hU]; exact isUnit_one
  have hx0 : x = 0 := by
    have e : U⁻¹ * (U * x * U⁻¹) * U = x := by
      calc U⁻¹ * (U * x * U⁻¹) * U = (U⁻¹ * U) * x * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
        _ = x := by rw [Matrix.nonsing_inv_mul _ hUu, Matrix.one_mul, Matrix.mul_one]
    rw [← e, hall, Matrix.mul_zero, Matrix.zero_mul]
  rw [← hxC, hx0]
  rfl
end GlobalTheory.LieCovol
