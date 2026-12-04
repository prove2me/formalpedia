-- Prove2me | solution 1 for GlobalTheory.GLq.IpCuspProd.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:26:20.278673+00:00
-- url     : https://prove2.me/submissions/0be79a83-e3c6-4074-b859-bfb9882ebf1c

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubsetStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Theorems.hex_21.hex_62.Thm_GlobalTheory_GLq_IpCuspProd_ip_prod
import Theorems.hex_99.hex_37.Thm_GlobalTheory_GLq_IpCuspProd_ip_sum_left
import Theorems.hex_8e.hex_c4.Thm_GlobalTheory_GLq_IpCuspProd_isClass_of_isChar
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_GLq_IpCuspProd_isChar_of_isCusp
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_GLq_IpCuspProd_degL_cons
import Theorems.hex_f4.hex_71.Thm_GlobalTheory_GLq_IpCuspProd_degL_perm
import Theorems.hex_26.hex_ac.Thm_GlobalTheory_GLq_IpCuspProd_eq_nil_of_degL
import Theorems.hex_1a.hex_2e.Thm_GlobalTheory_GLq_IpCuspProd_perm_split
import Theorems.hex_a0.hex_ee.Thm_GlobalTheory_GLq_IpCuspProd_mem_sort_map
import Theorems.hex_b3.hex_15.Thm_GlobalTheory_GLq_IpCuspProd_ip_triv
import Theorems.hex_c0.hex_ae.Thm_GlobalTheory_GLq_IpCuspProd_ip_sub_cusp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f4.hex_59.Thm_GlobalTheory_CharDec_isClass_of_isChar
import Theorems.hex_46.hex_ab.Thm_GlobalTheory_GLm_ProdChar_ip_prod
import Theorems.hex_7c.hex_58.Thm_GlobalTheory_GLqPerm_degL_perm
import Theorems.hex_3d.hex_af.Thm_GlobalTheory_GLqPerm_isClass_of_isChar
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_GLq_hcL_cons
import Theorems.hex_63.hex_5d.Thm_GlobalTheory_T_harishChandraProductList_isCharacter_and_perm_invariant
import Theorems.hex_88.hex_93.Thm_GlobalTheory_T_harishChandraRestriction_cuspidal_product_sum_subsets
import Theorems.hex_23.hex_1a.Thm_GlobalTheory_T_harishChandra_frobenius_reciprocity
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.IpCuspProd
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.IpCuspProd
theorem _root_.solution : ∀ (L' L : List (Pc g)) (n : ℕ), degL L = n → degL L' = n → (∀ p ∈ L, IsCusp p.2) →
    (∀ p ∈ L', IsCusp p.2) → (¬ L.Perm L' → ip (hcL L n) (hcL L' n) = 0) ∧
      (L.Perm L' → L.Nodup → ip (hcL L n) (hcL L' n) = 1) := by
  intro L'
  induction L' with
  | nil =>
    intro L n hL hL' hc _
    have hn : n = 0 := by rw [← hL']; rfl
    subst hn
    have := eq_nil_of_degL L hL hc
    subst this
    exact ⟨fun h => absurd (List.Perm.refl _) h, fun _ _ => ip_triv⟩
  | cons q M ih =>
    intro L n hL hL' hc hc'
    obtain ⟨a, ψ⟩ := q
    rw [degL_cons] at hL'
    dsimp only at hL'
    subst hL'
    have hψ : IsCusp ψ := hc' ⟨a, ψ⟩ (by simp)
    have hcM : ∀ p ∈ M, IsCusp p.2 := fun p hp => hc' p (by simp [hp])
    have hclass : IsClass (hcL L (a + degL M)) :=
      isClass_of_isChar (GlobalTheory.T.harishChandraProductList_isCharacter_and_perm_invariant g L L _ hL.symm (fun p hp => isChar_of_isCusp (hc p hp))).1
    have key : ip (hcL L (a + degL M)) (hcL (⟨a, ψ⟩ :: M) (a + degL M)) =
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin L.length))).filter (fun I => ∑ i ∈ I, (L.get i).1 = a),
          ip (hcL ((I.sort (· ≤ ·)).map L.get) a) ψ *
            ip (hcL ((Iᶜ.sort (· ≤ ·)).map L.get) (degL M)) (hcL M (degL M)) := by
      rw [hcL_cons]
      show ip _ (hcT a (degL M) (fun x y => ψ x * hcL M (degL M) y) _) = _
      rw [GlobalTheory.T.harishChandra_frobenius_reciprocity g a (degL M) _ rfl _ _ hclass]
      have hres := GlobalTheory.T.harishChandraRestriction_cuspidal_product_sum_subsets g L a (degL M) hL hc
      simp only [hres]
      rw [ip_sum_left]
      refine Finset.sum_congr rfl fun I _ => ?_
      exact ip_prod _ _ _ _
    have hrest : ∀ i : Fin L.length, L.get i = ⟨a, ψ⟩ →
        (L.Perm (⟨a, ψ⟩ :: ((({i} : Finset _)ᶜ.sort (· ≤ ·)).map L.get))) ∧
        degL ((({i} : Finset _)ᶜ.sort (· ≤ ·)).map L.get) = degL M := by
      intro i hi
      have hp := perm_split L {i}
      rw [Finset.sort_singleton, List.map_singleton, hi, List.singleton_append] at hp
      refine ⟨hp.symm, ?_⟩
      have := degL_perm hp
      rw [degL_cons, hL] at this
      dsimp only at this
      omega
    have hcRest : ∀ I : Finset (Fin L.length), ∀ p ∈ (Iᶜ.sort (· ≤ ·)).map L.get, IsCusp p.2 :=
      fun I p hp => hc p (mem_sort_map hp)
    refine ⟨fun hperm => ?_, fun hperm hnd => ?_⟩
    · rw [key]
      refine Finset.sum_eq_zero fun I hI => ?_
      rw [Finset.mem_filter] at hI
      rw [ip_sub_cusp L hc a ψ hψ I hI.2]
      split_ifs with hex
      · obtain ⟨i, rfl, hi⟩ := hex
        obtain ⟨hp, hd⟩ := hrest i hi
        rw [(ih _ _ hd rfl (hcRest _) hcM).1 (fun h => hperm (hp.trans (h.cons _))), mul_zero]
      · rw [zero_mul]
    · rw [key]
      have hq : (⟨a, ψ⟩ : Pc g) ∈ L := hperm.symm.subset (by simp)
      obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 hq
      have hmem : ({i₀} : Finset (Fin L.length)) ∈ (Finset.univ : Finset (Finset (Fin L.length))).filter
          (fun I => ∑ i ∈ I, (L.get i).1 = a) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_singleton, hi₀]
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · rw [ip_sub_cusp L hc a ψ hψ _ (Finset.mem_filter.1 hmem).2, if_pos ⟨i₀, rfl, hi₀⟩, one_mul]
        obtain ⟨hp, hd⟩ := hrest i₀ hi₀
        have hp' : ((({i₀} : Finset _)ᶜ.sort (· ≤ ·)).map L.get).Perm M := (hp.symm.trans hperm).cons_inv
        have hnd' := (List.nodup_cons.1 (hp.nodup_iff.1 hnd)).2
        exact (ih _ _ hd rfl (hcRest _) hcM).2 hp' hnd'
      · intro I hI hne
        rw [ip_sub_cusp L hc a ψ hψ I (Finset.mem_filter.1 hI).2]
        split_ifs with hex
        · obtain ⟨i, rfl, hi⟩ := hex
          exact absurd (by rw [(List.Nodup.get_inj_iff hnd).1 (hi.trans hi₀.symm)]) hne
        · rw [zero_mul]
end GlobalTheory.GLq.IpCuspProd
