-- Prove2me | solution 1 for GlobalTheory.FinGL.WhCutInd.degenerateWhittakerDim_parabolicInduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:02:04.950331+00:00
-- url     : https://prove2.me/submissions/ed8c674b-2bc7-45f9-885c-445f7eb0f740

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenCoindMackeyDoubleCosetsStatement
import Definitions.hex_f1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfRootInUnipotentRadicalStatement
import Definitions.hex_e6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfBlockCutCuspidalStatement
import Definitions.hex_3a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenSortingPermEqLeviWhittakerStatement
import Definitions.hex_f4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidal
import Theorems.hex_97.hex_8b.Thm_GlobalTheory_FinGL_WhCutInd_pm_conj
import Theorems.hex_d4.hex_96.Thm_GlobalTheory_FinGL_WhCutInd_pm_mul_inv_mem
import Theorems.hex_09.hex_9f.Thm_GlobalTheory_FinGL_WhCutInd_exists_pm
import Theorems.hex_49.hex_44.Thm_GlobalTheory_FinGL_WhCutInd_blk_eq_of_rel
import Theorems.hex_cc.hex_03.Thm_GlobalTheory_FinGL_WhCutInd_key_le_iff
import Theorems.hex_10.hex_53.Thm_GlobalTheory_FinGL_WhCutInd_key_eq_iff
import Theorems.hex_8d.hex_9c.Thm_GlobalTheory_FinGL_WhCutInd_sort_mem_iff
import Theorems.hex_75.hex_1a.Thm_GlobalTheory_FinGL_WhCutInd_exists_set
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_FinGL_WhCutInd_edgeSum_cut_mul
import Theorems.hex_a9.hex_e9.Thm_GlobalTheory_FinGL_WhCutInd_edgeSum_cut_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1c.hex_6a.Thm_GlobalTheory_FinGL_MackeyCosets_key
import Theorems.hex_31.hex_02.Thm_GlobalTheory_T_coindEigen_eq_bot_of_block_cut_cuspidal
import Theorems.hex_bb.hex_64.Thm_GlobalTheory_T_coindEigen_eq_bot_of_root_in_unipotent_radical
import Theorems.hex_2f.hex_67.Thm_GlobalTheory_T_coindEigen_sorting_perm_eq_levi_whittaker
import Theorems.hex_cc.hex_45.Thm_GlobalTheory_T_finrank_eigen_coind_mackey_double_cosets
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
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.WhCutInd
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.WhCutInd
theorem _root_.solution (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (r : ℕ) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V)
    (hσ : IsCuspDatum b σ) (j : ℕ) (hj : j < r ∨ j = 0) : whCut ψ (parInd b σ) j = splitDoublingNBlock b j * leviWh ψ b σ := by
  have hj' : j ≤ r := by omega
  set T := (Finset.univ.image b).powerset.filter fun J => (Finset.univ.filter fun i => b i ∈ J).card = j with hT
  have hmem : ∀ J : T, ∀ a, b (Tuple.sort (key b J.1) a) ∈ J.1 ↔ a.val < j := fun J a => by
    rw [sort_mem_iff, (Finset.mem_filter.1 J.2).2]
  have hsub : ∀ J J' : T, (∀ c, b (Tuple.sort (key b J.1) c) = b (Tuple.sort (key b J'.1) c)) → J.1 ⊆ J'.1 := by
    intro J J' h z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 J.2).1 hz)
    obtain ⟨a, rfl⟩ := (Tuple.sort (key b J.1)).surjective i
    rw [h, hmem, ← hmem J]
    exact hz
  unfold whCut
  rw [GlobalTheory.T.finrank_eigen_coind_mackey_double_cosets (GL (Fin r) F) (blockTri b) (unip F r) V σ (fun g => ψ (edgeSum (cutEdge j) g))
    (by simp only [edgeSum_cut_one, AddChar.map_zero_eq_one])
    (fun u hu u' hu' => by simp only [edgeSum_cut_mul j hu hu', AddChar.map_add_eq_mul])
    T (fun J => pm F (Tuple.sort (key b J.1)))
    (fun J J' p hp u hu e => Subtype.ext (Finset.Subset.antisymm
      (hsub J J' fun c => (blk_eq_of_rel hp hu e c).symm) (hsub J' J (blk_eq_of_rel hp hu e)))) ?_]
  · rw [Finset.sum_congr rfl (g := fun _ => leviWh ψ b σ) fun J _ => ?_]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      rfl
    · have hs := (Tuple.eq_sort_iff (f := key b J.1)).1 rfl
      unfold leviWh
      rw [GlobalTheory.T.coindEigen_sorting_perm_eq_levi_whittaker F ψ r V b σ hσ j (Tuple.sort (key b J.1)) _ (pm_conj _ _)]
      · exact fun a c hac e => hs.2 a c hac ((key_eq_iff b J.1 _ _).2 e)
      · intro a e c h1 h2 h3
        have h4 : key b J.1 _ ≤ key b J.1 _ := hs.1 h1
        have h5 : key b J.1 _ ≤ key b J.1 _ := hs.1 h2
        rw [← (key_eq_iff b J.1 _ _).2 h3] at h5
        exact (key_eq_iff b J.1 _ _).1 (le_antisymm h5 h4)
      · intro a c hac
        have h1 := hac.1
        have h2 := hac.2
        have h4 : key b J.1 _ ≤ key b J.1 _ := hs.1 (show a ≤ c from show a.val ≤ c.val by omega)
        rw [key_le_iff, hmem, hmem] at h4
        rcases h4 with h4 | h4
        · omega
        · exact h4.2
      · intro a c ha hc e
        have := (hmem J a).2 ha
        rw [e, hmem] at this
        omega
  · intro g
    obtain ⟨w, p, hp, u, hu, e⟩ := exists_pm hσ.mono g
    by_cases h1 : ∀ a c : Fin r, cutEdge j a c → b (w c) ≤ b (w a)
    · by_cases h2 : ∀ a c : Fin r, a.val < j → j ≤ c.val → b (w a) ≠ b (w c)
      · obtain ⟨J, hJ, h⟩ := exists_set b hj' w h1 h2
        refine Or.inl ⟨⟨J, hJ⟩, p * (pm F w * (pm F (Tuple.sort (key b J)))⁻¹),
          Subgroup.mul_mem _ hp (pm_mul_inv_mem h), u, hu, ?_⟩
        rw [e]
        group
      · push Not at h2
        obtain ⟨a, c, ha, hc, h⟩ := h2
        exact Or.inr ⟨pm F w, ⟨p, hp, u, hu, e⟩, GlobalTheory.T.coindEigen_eq_bot_of_block_cut_cuspidal F ψ r V b σ hσ j w _ (pm_conj _ _) a c ha hc h⟩
    · push Not at h1
      obtain ⟨a, c, hac, h⟩ := h1
      exact Or.inr ⟨pm F w, ⟨p, hp, u, hu, e⟩, GlobalTheory.T.coindEigen_eq_bot_of_root_in_unipotent_radical F ψ r V b σ hσ j w _ (pm_conj _ _) hψ a c hac h⟩
end GlobalTheory.FinGL.WhCutInd
