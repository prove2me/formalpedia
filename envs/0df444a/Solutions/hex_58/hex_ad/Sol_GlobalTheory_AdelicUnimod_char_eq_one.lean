-- Prove2me | solution 1 for GlobalTheory.AdelicUnimod.char_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:05:19.352985+00:00
-- url     : https://prove2.me/submissions/4feceaf2-355a-4763-9d26-36371125d77e

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Theorems.hex_0d.hex_ad.Thm_GlobalTheory_AdelicUnimod_hform_smul_left
import Theorems.hex_ed.hex_04.Thm_GlobalTheory_AdelicUnimod_hform_unitary
import Theorems.hex_e6.hex_b8.Thm_GlobalTheory_AdelicUnimod_refl_mulVec
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_AdelicUnimod_mul_mulVec_UJ
import Theorems.hex_27.hex_3c.Thm_GlobalTheory_AdelicUnimod_exists_refl
import Theorems.hex_eb.hex_4e.Thm_GlobalTheory_AdelicUnimod_char_refl
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AdelicUnimod
variable {B : Type} [CommRing B] {n : Type} [Fintype n] [DecidableEq n] {σ : B →+* B} {J M : Matrix n n B}
namespace GlobalTheory.AdelicUnimod
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hF : Framed σ J M) (hgen : Generic σ) (χ : UJ σ J →* ℝ≥0)
    (hχ : ∀ g g' : UJ σ J, mat g' * M = M * (mat g).map σ → χ g' = χ g)
    (g : UJ σ J) : χ g = 1 := by
  obtain ⟨hJ, ⟨Q, a, hQ, ha, hD⟩, hM, -⟩ := hF
  let v : n → n → B := fun i => Q *ᵥ Pi.single i 1
  have hv : ∀ i j, hform σ J (v i) (v j) = diagonal a i j := fun i j => by
    rw [hform_mulVec, hD, hform_single]
  have key : ∀ (s : Finset n) (g : UJ σ J), (∀ j ∉ s, mat g *ᵥ v j = v j) → χ g = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      have : (mat g) * Q = 1 * Q := by
        ext i j
        have := congrFun (hg j (by simp)) i
        simp only [v] at this
        rw [mulVec_mulVec] at this
        simpa only [mulVec_single_one, col_apply, one_mul] using this
      rw [show g = 1 from Subtype.ext (Units.ext (hQ.mul_right_cancel this)), map_one]
    | insert i s hi ih =>
      intro g hg
      have hii : hform σ J (v i) (v i) = a i := by rw [hv, diagonal_apply_eq]
      have hij : ∀ j ∉ insert i s, hform σ J (v i) (v j) = 0 := fun j hj => by
        rw [hv, diagonal_apply_ne]
        rintro rfl
        simp at hj
      have hσa : σ (a i) = a i := by rw [← hii, hform_symm hσ hJ]
      obtain ⟨u, hu, hu1, hu2⟩ := hgen _ (hform σ J (mat g *ᵥ v i) (v i)) (ha i) hσa
      obtain ⟨a', ha'⟩ := (ha i).exists_left_inv
      have hσa' : σ a' = a' := by
        have := congrArg σ ha'
        rw [map_mul, hσa, map_one] at this
        linear_combination a' * this - σ a' * ha'
      have hc : a' * (1 - u) + σ (a' * (1 - u)) = a' * (1 - u) * σ (a' * (1 - u)) * hform σ J (v i) (v i) := by
        rw [map_mul, map_sub, map_one, hσa', hii]
        linear_combination (-a' * (1 - u) * (1 - σ u)) * ha' - a' * hu
      set t := refl hσ hJ (v i) _ hc
      have ht : χ t = 1 := char_refl hσ hJ hM hgen χ hχ _ _ hc (hii ▸ ha i)
      have hti : mat t *ᵥ v i = u • v i := by
        rw [refl_mulVec, hii]
        funext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(1 - u) * v i k) * ha'
      have hgt : mat (g * t) *ᵥ v i = u • (mat g *ᵥ v i) := by
        rw [mul_mulVec_UJ, hti, mulVec_smul]
      have hgtj : ∀ j ∉ insert i s, mat (g * t) *ᵥ v j = v j := fun j hj => by
        rw [mul_mulVec_UJ, refl_mulVec, hij j hj, mul_zero, zero_smul, sub_zero, hg j hj]
      have hw : hform σ J (mat (g * t) *ᵥ v i) (v i) =
          σ u * hform σ J (mat g *ᵥ v i) (v i) := by rw [hgt, hform_smul_left]
      obtain ⟨c₀, hc₀, hρ⟩ := exists_refl hσ hJ (hform_unitary (g * t) (v i) (v i)) (by rwa [hii, hw])
      have hρ1 := char_refl hσ hJ hM hgen χ hχ _ _ hc₀ (by
        rw [hform_sub_smul_left, hform_sub_smul_right, hform_sub_smul_right, hform_unitary,
          ← hform_symm hσ hJ (_ *ᵥ v i) (v i), hw, hii, map_mul, hσ, map_one]
        convert hu2 using 1
        ring)
      have hρj : ∀ j ∉ insert i s, mat (refl hσ hJ _ c₀ hc₀) *ᵥ v j = v j := fun j hj => by
        rw [refl_mulVec, hform_sub_smul_left, ← hgtj j hj, hform_unitary, hgtj j hj, hij j hj]
        simp
      set ρ := refl hσ hJ _ c₀ hc₀
      have h3 := ih (ρ⁻¹ * (g * t)) fun j hj => by
        have : mat (g * t) *ᵥ v j = (ρ : GL n B) *ᵥ v j := by
          by_cases h : j = i
          · rw [h, hρ]
          · have hj' : j ∉ insert i s := by simp [h, hj]
            rw [hgtj j hj', hρj j hj']
        rw [mul_mulVec_UJ, this, ← mul_mulVec_UJ, inv_mul_cancel]
        exact one_mulVec _
      have h4 : g * t = ρ * (ρ⁻¹ * (g * t)) := by group
      have h5 := congrArg χ h4
      rwa [map_mul, map_mul χ ρ, h3, hρ1, ht, mul_one, mul_one] at h5
  exact key Finset.univ g (by simp)
end GlobalTheory.AdelicUnimod
