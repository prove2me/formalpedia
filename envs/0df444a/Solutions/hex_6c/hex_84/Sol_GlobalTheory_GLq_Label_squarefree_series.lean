-- Prove2me | solution 1 for GlobalTheory.GLq.Label.squarefree_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:10.448974+00:00
-- url     : https://prove2.me/submissions/69bf49fb-b3d4-412f-875e-2b4d24dbb032

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansionStatement
import Definitions.hex_2b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLnStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_b8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZeroStatement
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackeyStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Theorems.hex_8d.hex_a4.Thm_GlobalTheory_GLq_Label_lab_eq
import Theorems.hex_85.hex_cc.Thm_GlobalTheory_GLq_Label_cusp_snd
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_GLq_Label_char_snd
import Theorems.hex_a5.hex_f0.Thm_GlobalTheory_GLq_Label_prod_props
import Theorems.hex_66.hex_16.Thm_GlobalTheory_GLq_Label_factors_prod
import Theorems.hex_48.hex_c6.Thm_GlobalTheory_GLq_Label_exists_section
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_ae.Thm_GlobalTheory_T_centralIdempotentOfIrrCharacter_orthogonal_central
import Theorems.hex_ec.hex_bf.Thm_GlobalTheory_T_characterPairing_harishChandra_cuspidal_mackey
import Theorems.hex_48.hex_fd.Thm_GlobalTheory_T_character_decomposition_and_classFunction_expansion
import Theorems.hex_07.hex_04.Thm_GlobalTheory_T_cuspidalCharacter_label_unique_GLn
import Theorems.hex_63.hex_5d.Thm_GlobalTheory_T_harishChandraProductList_isCharacter_and_perm_invariant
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Label
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.Label
theorem _root_.solution (L : LabelDatum g) (hg : 5 ≤ g) (hG : Green) (n : ℕ) (f : (ZMod g)[X])
    (hm : f.Monic) (hn : f.natDegree = n) (h0 : f.coeff 0 ≠ 0) (hs : Squarefree f) :
    ∃ Q : List ((ZMod g)[X] × Pc g),
      (∀ p ∈ Q, IsCuspOf L p.1 p.2.2 ∧ p.2.2 1 = ∏ i ∈ Finset.Ico 1 p.2.1, ((g : ℂ) ^ i - 1)) ∧
      ((Q.map Prod.fst : List _) : Multiset _) = UniqueFactorizationMonoid.normalizedFactors f ∧
      degL (Q.map Prod.snd) = n ∧
      {χ : Gn g n → ℂ | IsIrr χ ∧ HasLabel L χ f} = {hcL (Q.map Prod.snd) n} := by
  obtain ⟨t, ht⟩ := exists_section L hG
  have hf0 : f ≠ 0 := hm.ne_zero
  set l := (UniqueFactorizationMonoid.normalizedFactors f).toList with hl
  have hmem : ∀ P ∈ l, IsPrimeLab P.natDegree P := by
    intro P hP
    rw [hl, Multiset.mem_toList] at hP
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor P hP
    obtain ⟨q, hq⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    refine ⟨?_, hirr, ?_, rfl⟩
    · rw [← hnorm]
      exact Polynomial.monic_normalize hirr.ne_zero
    · intro hP0
      apply h0
      rw [hq, Polynomial.mul_coeff_zero, hP0, zero_mul]
  let s : (ZMod g)[X] → Pc g := fun P => ⟨P.natDegree, t P⟩
  set Q : List ((ZMod g)[X] × Pc g) := l.map fun P => (P, s P) with hQdef
  have hQ : ∀ p ∈ Q, IsCuspOf L p.1 p.2.2 ∧ p.2.2 1 = ∏ i ∈ Finset.Ico 1 p.2.1, ((g : ℂ) ^ i - 1) := by
    intro p hp
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hp
    exact ht P (hmem P hP)
  have hQc : ∀ p ∈ Q, IsCuspOf L p.1 p.2.2 := fun p hp => (hQ p hp).1
  have hQfst : Q.map Prod.fst = l := by
    rw [hQdef, List.map_map]
    exact List.map_id'' (fun _ => rfl) l
  have hQsnd : Q.map Prod.snd = (Q.map Prod.fst).map s := by
    simp only [hQdef, List.map_map]
    rfl
  have hcoe : ((Q.map Prod.fst : List _) : Multiset _) = UniqueFactorizationMonoid.normalizedFactors f := by
    rw [hQfst, hl, Multiset.coe_toList]
  obtain ⟨hpm, hpd, -⟩ := prod_props L Q hQc
  have hprod : (Q.map Prod.fst).prod = f := by
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf0
    rw [← hcoe, Multiset.prod_coe] at hassoc
    exact Polynomial.eq_of_monic_of_associated hpm hm hassoc
  have hdeg : degL (Q.map Prod.snd) = n := by
    rw [← hpd, hprod, hn]
  have hlnd : l.Nodup := by
    have : (l : Multiset (ZMod g)[X]).Nodup := by
      rw [hl, Multiset.coe_toList]
      exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf0).1 hs
    exact Multiset.coe_nodup.1 this
  have hnd : (Q.map Prod.snd).Nodup := by
    rw [hQsnd, hQfst]
    refine List.Nodup.map_on ?_ hlnd
    intro P hP P' hP' he
    have e1 := lab_eq L hg (s P) P (ht P (hmem P hP)).1
    have e2 := lab_eq L hg (s P') P' (ht P' (hmem P' hP')).1
    rw [← e1, ← e2, he]
  have hcusps := cusp_snd L Q hQc
  have hchar := (GlobalTheory.T.harishChandraProductList_isCharacter_and_perm_invariant g (Q.map Prod.snd) (Q.map Prod.snd) n hdeg.symm (char_snd L Q hQc)).1
  have hnorm1 := (GlobalTheory.T.characterPairing_harishChandra_cuspidal_mackey g _ _ n hdeg hdeg hcusps hcusps).2 hnd
  have hirr : IsIrr (hcL (Q.map Prod.snd) n) := (GlobalTheory.T.character_decomposition_and_classFunction_expansion _ _).2.2.2.1 hchar hnorm1
  refine ⟨Q, hQ, hcoe, hdeg, ?_⟩
  ext χ
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hχ, Q', hQ', hd', hf', hip'⟩
    have key : ∀ p ∈ Q', p.2 = s p.1 := by
      rintro ⟨P, d, χ'⟩ hp
      have hc := hQ' _ hp
      have hd : P.natDegree = d := hc.1.2.2.2
      subst hd
      have e := (GlobalTheory.T.cuspidalCharacter_label_unique_GLn g L hg P.natDegree P P (t P) χ' (ht P hc.1).1).2 hG hc
      show (⟨P.natDegree, χ'⟩ : Pc g) = ⟨P.natDegree, t P⟩
      rw [e]
    have hsnd' : Q'.map Prod.snd = (Q'.map Prod.fst).map s := by
      rw [List.map_map]
      exact List.map_congr_left key
    have hperm : (Q'.map Prod.fst).Perm (Q.map Prod.fst) := by
      apply Multiset.coe_eq_coe.1
      rw [factors_prod L Q' hQ', ← hf', hcoe]
    have hperm2 : (Q'.map Prod.snd).Perm (Q.map Prod.snd) := by
      rw [hsnd', hQsnd]
      exact hperm.map s
    have hhc := (GlobalTheory.T.harishChandraProductList_isCharacter_and_perm_invariant g (Q'.map Prod.snd) (Q.map Prod.snd) n hd'.symm
      (char_snd L Q' hQ')).2 hperm2
    rw [hhc] at hip'
    by_contra hne
    rw [(GlobalTheory.T.centralIdempotentOfIrrCharacter_orthogonal_central _ χ _ hχ hirr).2.2, if_neg hne] at hip'
    exact hip' rfl
  · rintro rfl
    refine ⟨hirr, Q, hQc, hdeg, hprod.symm, ?_⟩
    rw [hnorm1]
    exact one_ne_zero
end GlobalTheory.GLq.Label
