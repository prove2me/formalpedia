-- Prove2me | solution 1 for GlobalTheory.TypeCharProduct.ind_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:40:00.414149+00:00
-- url     : https://prove2.me/submissions/b2d4639a-b8e2-4639-acf0-779e2e96e29a

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
import Theorems.hex_32.hex_2c.Thm_GlobalTheory_TypeCharProduct_sum_comp_surj
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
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
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.TypeCharProduct
variable {G L : Type} [Group G] [Fintype G] [Group L] [Fintype L]
namespace GlobalTheory.TypeCharProduct
theorem _root_.solution (Q : Subgroup G) (π : G → L) (hmul : ∀ a ∈ Q, ∀ b ∈ Q, π (a * b) = π a * π b)
    (hπ : ∀ l, ∃ q ∈ Q, π q = l) (A : G → ℂ) (hA : ∀ z ∈ Q, ∀ q ∈ Q, A (q⁻¹ * z * q) = A z)
    (P' : L → Prop) (f' : L → ℂ) :
    ind (fun g => g ∈ Q) (fun g => A g * ind P' f' (π g)) =
      ind (fun g => g ∈ Q ∧ P' (π g)) (fun g => A g * f' (π g)) := by
  funext x
  let φ : Q →* L := MonoidHom.mk' (fun q => π q) fun a b => hmul _ a.2 _ b.2
  have hφ : Function.Surjective φ := fun l => by
    obtain ⟨q, hq, rfl⟩ := hπ l
    exact ⟨⟨q, hq⟩, rfl⟩
  have hL : (Fintype.card L : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hQ : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcQ : (Finset.univ.filter fun g => g ∈ Q).card = Fintype.card Q := by
    rw [Fintype.card_subtype]
  have hc : (Fintype.card L : ℂ) * ((Finset.univ.filter fun g => g ∈ Q ∧ P' (π g)).card : ℂ) =
      (Fintype.card Q : ℂ) * ((Finset.univ.filter P').card : ℂ) := by
    have h := sum_comp_surj Q φ hφ fun l => if P' l then 1 else 0
    rw [Finset.sum_boole, Finset.sum_boole] at h
    rw [← h]
    congr 2
    symm
    refine Finset.card_bij (fun q _ => (q : G)) ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2, (Finset.mem_filter.1 hq).2⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact ⟨⟨g, hg.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.2⟩, rfl⟩
  set F : G → ℂ := fun g => if g ∈ Q ∧ P' (π g) then A g * f' (π g) else 0 with hF
  have key : ∀ z : G, (Fintype.card Q : ℂ) * (if z ∈ Q then A z * ind P' f' (π z) else 0) =
      ((Finset.univ.filter P').card : ℂ)⁻¹ * (Fintype.card L : ℂ) * ∑ q : Q, F ((q : G)⁻¹ * z * q) := by
    intro z
    by_cases hz : z ∈ Q
    · rw [if_pos hz]
      have h := sum_comp_surj Q φ hφ fun l => if P' (l⁻¹ * π z * l) then f' (l⁻¹ * π z * l) else 0
      have h2 : ∀ q : Q, F ((q : G)⁻¹ * z * q) =
          A z * if P' ((φ q)⁻¹ * π z * φ q) then f' ((φ q)⁻¹ * π z * φ q) else 0 := by
        intro q
        have hm : (q : G)⁻¹ * z * q ∈ Q := Q.mul_mem (Q.mul_mem (Q.inv_mem q.2) hz) q.2
        have e : π ((q : G)⁻¹ * z * q) = (φ q)⁻¹ * π z * φ q := by
          have := map_mul φ (q⁻¹ * ⟨z, hz⟩) q
          rw [map_mul φ q⁻¹, map_inv] at this
          exact this
        simp only [hF, hm, true_and, e, hA z hz q q.2, mul_ite, mul_zero]
      simp only [h2, ← Finset.mul_sum]
      unfold ind
      linear_combination (-(((Finset.univ.filter P').card : ℂ)⁻¹ * A z)) * h
    · rw [if_neg hz, mul_zero, Finset.sum_eq_zero, mul_zero]
      intro q _
      refine if_neg fun h => hz ?_
      have := Q.mul_mem (Q.mul_mem q.2 h.1) (Q.inv_mem q.2)
      simpa [mul_assoc] using this
  have hs : ∀ q : Q, ∑ y : G, F ((q : G)⁻¹ * (y⁻¹ * x * y) * q) = ∑ y : G, F (y⁻¹ * x * y) := fun q =>
    Fintype.sum_equiv (Equiv.mulRight (q : G)) _ _ fun y => by
      congr 1
      simp only [Equiv.coe_mulRight]
      group
  have h3 : (Fintype.card Q : ℂ) * ∑ y : G, (if y⁻¹ * x * y ∈ Q then A (y⁻¹ * x * y) * ind P' f' (π (y⁻¹ * x * y)) else 0) =
      (Fintype.card Q : ℂ) * (((Finset.univ.filter P').card : ℂ)⁻¹ * (Fintype.card L : ℂ) * ∑ y : G, F (y⁻¹ * x * y)) := by
    rw [Finset.mul_sum]
    simp only [key]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h4 := mul_left_cancel₀ hQ h3
  have h5 : ((Finset.univ.filter fun g => g ∈ Q ∧ P' (π g)).card : ℂ) =
      (Fintype.card L : ℂ)⁻¹ * ((Fintype.card Q : ℂ) * ((Finset.univ.filter P').card : ℂ)) := by
    rw [← hc, inv_mul_cancel_left₀ hL]
  suffices hh : ((Finset.univ.filter fun g => g ∈ Q).card : ℂ)⁻¹ * ∑ y : G,
      (if y⁻¹ * x * y ∈ Q then A (y⁻¹ * x * y) * ind P' f' (π (y⁻¹ * x * y)) else 0) =
    ((Finset.univ.filter fun g => g ∈ Q ∧ P' (π g)).card : ℂ)⁻¹ * ∑ y : G, F (y⁻¹ * x * y) by
    rw [ind, ind]
    convert hh
  rw [h4, hcQ, h5, mul_inv, mul_inv, inv_inv]
  ring
end GlobalTheory.TypeCharProduct
