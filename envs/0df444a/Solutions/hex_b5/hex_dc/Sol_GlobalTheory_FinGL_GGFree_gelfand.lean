-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.gelfand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:37:59.741716+00:00
-- url     : https://prove2.me/submissions/682ca7b4-63a4-43fb-80ce-5121e6940535

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Theorems.hex_e2.hex_ef.Thm_GlobalTheory_FinGL_GGFree_mul_avg
import Theorems.hex_e1.hex_70.Thm_GlobalTheory_FinGL_GGFree_avg_mul
import Theorems.hex_d5.hex_81.Thm_GlobalTheory_FinGL_GGFree_finrank_le_one_of_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (τ : Representation ℂ G V) (U : Subgroup G) [Fintype U] (χ : G → ℂ)
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution [FiniteDimensional ℂ V] (hτ : τ.IsIrreducible) (h1 : χ 1 = 1)
    (hmul : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u')
    (σ : G → G) (σmul : ∀ x y, σ (x * y) = σ y * σ x) (σσ : ∀ x, σ (σ x) = x)
    (σU : ∀ u ∈ U, σ u ∈ U) (σχ : ∀ u ∈ U, χ (σ u) = χ u)
    (hB : ∀ g, ∃ u ∈ U, ∃ u' ∈ U, ∃ n, g = u * n * u' ∧
      ((∀ a ∈ U, ∀ b ∈ U, a * n = n * b → χ a = χ b) → σ n = n)) :
    finrank ℂ (eig τ U χ) ≤ 1 := by
  refine finrank_le_one_of_comm τ U χ hτ h1 hmul ?_
  set E := avg τ U χ with hE
  have hT : ∀ u ∈ U, ∀ u' ∈ U, ∀ n, E * τ (u * n * u') * E = (χ u * χ u') • (E * τ n * E) := by
    intro u hu u' hu' n
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, avg_mul τ U χ hmul u hu, mul_assoc, mul_avg τ U χ hmul u' hu']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (χ u')]
    rfl
  have hz : ∀ n, ∀ a ∈ U, ∀ b ∈ U, a * n = n * b → χ a ≠ χ b → E * τ n * E = 0 := by
    intro n a ha b hb e hne
    have e1 := hT a ha 1 U.one_mem n
    have e2 := hT 1 U.one_mem b hb n
    rw [mul_one, e, h1, mul_one] at e1
    rw [one_mul, h1, one_mul, e1, ← sub_eq_zero, ← sub_smul] at e2
    exact (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hne)
  have hσ : ∀ x, E * τ (σ x) * E = E * τ x * E := by
    intro x
    obtain ⟨u, hu, u', hu', n, rfl, hn⟩ := hB x
    rw [σmul, σmul, ← mul_assoc (σ u'), hT _ (σU _ hu') _ (σU _ hu), hT _ hu _ hu', σχ _ hu, σχ _ hu', mul_comm (χ u')]
    congr 1
    by_cases hg : ∀ a ∈ U, ∀ b ∈ U, a * n = n * b → χ a = χ b
    · rw [hn hg]
    · push Not at hg
      obtain ⟨a, ha, b, hb, e, hne⟩ := hg
      rw [hz n a ha b hb e hne, hz (σ n) (σ b) (σU _ hb) (σ a) (σU _ ha) (by rw [← σmul, ← σmul, e])
        (by rw [σχ _ ha, σχ _ hb]; exact hne.symm)]
  have hexp : ∀ g h, E * τ g * E * τ h * E = ∑ u : U, χ ((u : G)⁻¹) • (E * τ (g * u * h) * E) := by
    intro g h
    have : τ g * E * τ h = ∑ u : U, χ ((u : G)⁻¹) • τ (g * u * h) := by
      rw [hE, avg, Finset.mul_sum, Finset.sum_mul]
      simp
    calc E * τ g * E * τ h * E = E * (τ g * E * τ h) * E := by simp only [mul_assoc]
      _ = _ := by rw [this, Finset.mul_sum, Finset.sum_mul]; simp
  have hinv : ∀ u ∈ U, χ ((σ u)⁻¹) = χ u⁻¹ := by
    intro u hu
    have e1 : χ (σ u) * χ (σ u)⁻¹ = 1 := by rw [← hmul _ (σU _ hu) _ (U.inv_mem (σU _ hu))]; simp [h1]
    have e2 : χ u * χ u⁻¹ = 1 := by rw [← hmul _ hu _ (U.inv_mem hu)]; simp [h1]
    rw [σχ _ hu] at e1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e2) (e1.trans e2.symm)
  let s : U ≃ U := Function.Involutive.toPerm (fun u => ⟨σ u, σU _ u.2⟩) fun u => Subtype.ext (σσ _)
  have hE2 : ∀ g h, E * τ g * E * τ h * E = E * τ (σ h) * E * τ (σ g) * E := by
    intro g h
    rw [hexp, hexp]
    refine Fintype.sum_equiv s _ _ fun u => ?_
    have : ((s u : U) : G) = σ u := rfl
    rw [this, hinv _ u.2, ← hσ, σmul, σmul, mul_assoc (σ h)]
  intro g h
  rw [hE2, hσ, mul_assoc (E * τ h) E, mul_assoc (E * τ h), hσ]
  simp only [mul_assoc]
end GlobalTheory.FinGL.GGFree
