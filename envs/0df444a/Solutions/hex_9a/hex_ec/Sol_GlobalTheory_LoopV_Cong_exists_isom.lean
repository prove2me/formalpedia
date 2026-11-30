-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.exists_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:49:15.625927+00:00
-- url     : https://prove2.me/submissions/37bf7152-1e0f-41dd-b91c-77702dfb40b7

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_f9.hex_3b.Thm_P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6
import Theorems.hex_aa.hex_20.Thm_GlobalTheory_LoopV_Cong_hT_comb_left
import Theorems.hex_53.hex_55.Thm_GlobalTheory_LoopV_Cong_hT_comb_right
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_SA_IsComp_congr
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_SA_IsPairMap_congr
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_SA_IsSig_congr
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.LoopV.Cong
theorem _root_.solution (v : ι → S.V) (Γ A : Matrix ι ι E) (hΓ : ∀ p q, Γ p q = S.hT (v p) (v q))
    (hdet : Γ.det ≠ 0) (hA : Aᴴ * Γ * A = Γ) :
    ∃ n ∈ Formalism.HermitianLatticesTheory.isom S.hT,
      ∀ x, n x = x + ∑ p, ((A - 1) *ᵥ (Γ⁻¹ *ᵥ fun q => S.hT (v q) x)) p • v p := by
  set B := A - 1 with hB
  have hU : IsUnit Γ.det := isUnit_iff_ne_zero.mpr hdet
  have hH : Γᴴ = Γ := by
    ext p q
    rw [Matrix.conjTranspose_apply, hΓ, hΓ, herm' (v p) (v q)]
  have hBm : Γ * B + (Bᴴ * Γ + Bᴴ * Γ * B) = 0 := by
    have hBH : Bᴴ = Aᴴ - 1 := by rw [hB, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [hBH, hB]
    have e : Γ * (A - 1) + ((Aᴴ - 1) * Γ + (Aᴴ - 1) * Γ * (A - 1)) = Aᴴ * Γ * A - Γ := by
      simp only [mul_sub, sub_mul, mul_one, one_mul]
      abel
    rw [e, hA, sub_self]
  let g : S.V →ₗ[E] S.V :=
    { toFun := fun x => ∑ p, (B *ᵥ (Γ⁻¹ *ᵥ fun q => S.hT (v q) x)) p • v p
      map_add' := fun x y => by
        have hxy : (fun q => S.hT (v q) (x + y)) = (fun q => S.hT (v q) x) + (fun q => S.hT (v q) y) := by
          funext q
          simp
        rw [hxy, Matrix.mulVec_add, Matrix.mulVec_add, ← Finset.sum_add_distrib]
        simp [add_smul]
      map_smul' := fun c x => by
        have hcx : (fun q => S.hT (v q) (c • x)) = c • (fun q => S.hT (v q) x) := by
          funext q
          simp
        rw [hcx, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp [Finset.smul_sum, mul_smul] }
  let f : S.V →ₗ[E] S.V := LinearMap.id + g
  have hW : ∀ s t : ι → E, S.hT (∑ p, s p • v p) (∑ q, t q • v q) = star s ⬝ᵥ (Γ *ᵥ t) := by
    intro s t
    rw [hT_comb_left]
    congr 1
    funext p
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => by rw [hΓ, mul_comm]
  have hiso : ∀ x y, S.hT (f x) (f y) = S.hT x y := by
    intro x y
    obtain ⟨ux, hux⟩ : ∃ u, u = Γ⁻¹ *ᵥ fun q => S.hT (v q) x := ⟨_, rfl⟩
    obtain ⟨uy, huy⟩ : ∃ u, u = Γ⁻¹ *ᵥ fun q => S.hT (v q) y := ⟨_, rfl⟩
    have hfx : f x = x + ∑ p, (B *ᵥ ux) p • v p := by rw [hux]; rfl
    have hfy : f y = y + ∑ p, (B *ᵥ uy) p • v p := by rw [huy]; rfl
    have hcx : (fun q => S.hT (v q) x) = Γ *ᵥ ux := by
      rw [hux, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
    have hcy : (fun q => S.hT (v q) y) = Γ *ᵥ uy := by
      rw [huy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
    have key : star (Γ *ᵥ ux) ⬝ᵥ (B *ᵥ uy) + (star (B *ᵥ ux) ⬝ᵥ (Γ *ᵥ uy) +
        star (B *ᵥ ux) ⬝ᵥ (Γ *ᵥ (B *ᵥ uy))) = 0 := by
      simp only [star_mulVec, hH, dotProduct_mulVec, vecMul_vecMul]
      rw [← add_dotProduct, ← add_dotProduct, ← vecMul_add, ← vecMul_add, hBm, vecMul_zero, zero_dotProduct]
    rw [hfx, hfy]
    simp only [map_add, LinearMap.add_apply]
    rw [hW (B *ᵥ ux) (B *ᵥ uy), hT_comb_left v (B *ᵥ ux) y, hT_comb_right v (B *ᵥ uy) x, hcx, hcy]
    linear_combination key
  have hinj : Function.Injective f := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply S.nondeg.1
    intro w
    rw [← hiso (x - y) w, map_sub, hxy, sub_self, map_zero, LinearMap.zero_apply]
  refine ⟨LinearEquiv.ofInjectiveEndo f hinj, hiso, fun x => rfl⟩
end GlobalTheory.LoopV.Cong
