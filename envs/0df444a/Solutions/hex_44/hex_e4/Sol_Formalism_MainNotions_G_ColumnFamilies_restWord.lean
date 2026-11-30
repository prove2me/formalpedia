-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:43.220457+00:00
-- url     : https://prove2.me/submissions/05329083-8f29-4f2f-a318-e8e45e4bb36d

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
import Theorems.hex_4a.hex_ee.Thm_Formalism_MainNotions_G_ColumnFamilies_partialAct_eq_fullAct_of_vars_lt
import Theorems.hex_62.hex_58.Thm_Formalism_MainNotions_G_ColumnFamilies_partialAct_fix_of_vars_ge
import Theorems.hex_f8.hex_a7.Thm_Formalism_MainNotions_G_ColumnFamilies_partialWeight_eq_torusWeight_of_lt
import Theorems.hex_97.hex_fb.Thm_Formalism_MainNotions_G_ColumnFamilies_partialWeight_eq_zero_of_ge
import Theorems.hex_be.hex_de.Thm_Formalism_MainNotions_G_ColumnFamilies_fullAct_pathWord_support_dominated
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_cc.hex_b0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A0_pathWord_card
import Theorems.hex_cc.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A0_trunc
import Theorems.hex_22.hex_6a.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_isIndex_can
import Theorems.hex_66.hex_76.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1hw_isIndex_can
import Theorems.hex_01.hex_0d.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_exists_cols
import Theorems.hex_86.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_psi_eq_prod
import Theorems.hex_59.hex_9e.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_DominanceOrderLemmas_vars_act
import Theorems.hex_5e.hex_f4.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_DominanceOrderLemmas_vars_of_polB
import Theorems.hex_1a.hex_e2.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_pathProductDegrees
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
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestWord := by
  classical
  intro L _ n N i isVec B μ I g gi hg hp hI hi e he
  rcases subsingleton_or_nontrivial L with hs | hnt
  · exfalso
    have h0 : actI isVec i g gi (psiPath L isVec μ N I) = 0 := Subsingleton.elim _ _
    rw [h0] at he
    simp at he
  have hpi : IsPath n isVec B μ i :=
    ⟨hp.1, fun j hj => hp.2.1 j (hj.trans hi), fun j hj => hp.2.2 j (lt_of_lt_of_le hj hi)⟩
  let gu : (Matrix (Fin n) (Fin n) L)ˣ := ⟨g, gi, hg, mul_eq_one_comm.1 hg⟩
  obtain ⟨F1, hF1⟩ := A3ev.exists_cols hp
  obtain ⟨F2, hF2⟩ := A3ev.exists_cols hpi
  obtain ⟨F, hF⟩ : ∃ F, F = F1 ∪ F2 := ⟨_, rfl⟩
  have hFN : A3ev.Cols isVec μ N F := fun c hc => hF1 c (fun h => hc (hF ▸ Finset.mem_union_left _ h))
  have hFi : A3ev.Cols isVec μ i F := fun c hc => hF2 c (fun h => hc (hF ▸ Finset.mem_union_right _ h))
  choose Q hQ1 hQ2 using fun c : ℤ => A0.trunc L n i isVec μ c N hi (I c)
  have hexp : psiPath L isVec μ N I = ∑ p ∈ F.pi (fun _ => (univ : Finset (Finset (Fin n)))),
      (∏ c ∈ F, pathWord isVec μ c (fun j a => (X (j, a) : MvPolynomial (ℕ × Fin n) L)) i (A3ev.extF F p c)) *
        (∏ c ∈ F, Q c (A3ev.extF F p c)) := by
    rw [A3ev.psi_eq_prod L hFN hI, Finset.prod_congr rfl (fun c _ => hQ2 c), Finset.prod_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_attach F]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [A3ev.extF, x.2]
  rw [hexp, map_sum] at he
  obtain ⟨p, -, hpe⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum he)
  obtain ⟨I', hI'⟩ : ∃ I', I' = A3ev.extF F p := ⟨_, rfl⟩
  rw [← hI'] at hpe
  by_cases hidx : IsIndex (μ i) I'
  · have h1 : ∏ c ∈ F, pathWord isVec μ c (fun j a => (X (j, a) : MvPolynomial (ℕ × Fin n) L)) i (I' c) =
        psiPath L isVec μ i I' := (A3ev.psi_eq_prod L hFi hidx).symm
    rw [h1, map_mul] at hpe
    have hv1 : ∀ x ∈ (psiPath L isVec μ i I').vars, x.1 < i := by
      refine DominanceOrderLemmas.vars_of_polB (N := i) (B := B) ?_
      rw [polB, Submodule.mem_iInf]
      intro j
      exact (pathProductDegrees L n i isVec B μ I' hpi hidx).2 j
    have hv2 : ∀ x ∈ (∏ c ∈ F, Q c (I' c)).vars, i ≤ x.1 := by
      intro x hx
      obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 (vars_prod _ hx)
      exact (mem_supported.1 (hQ1 c (I' c))) (Finset.mem_coe.2 hc)
    rw [partialAct_eq_fullAct_of_vars_lt _ _ _ _ hv1, partialAct_fix_of_vars_ge _ _ _ _ hv2] at hpe
    obtain ⟨e1, he1, e2, he2, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hpe)
    have hw2 : Finsupp.weight (wtI (n := n) isVec i) e2 = 0 :=
      partialWeight_eq_zero_of_ge isVec i fun x hx => hv2 x ((mem_vars_iff_mem_support x).2 ⟨e2, he2, hx⟩)
    have hw1 : Finsupp.weight (wtI isVec i) e1 = Finsupp.weight (torusW isVec) e1 :=
      partialWeight_eq_torusWeight_of_lt isVec i fun x hx =>
        DominanceOrderLemmas.vars_act isVec g gi hv1 x ((mem_vars_iff_mem_support x).2 ⟨e1, he1, hx⟩)
    rw [map_add, hw2, add_zero, hw1]
    exact fullAct_pathWord_support_dominated isVec B μ i I' gu hpi hidx e1 he1
  · exfalso
    have hz : ∏ c ∈ F, pathWord isVec μ c (fun j a => (X (j, a) : MvPolynomial (ℕ × Fin n) L)) i (I' c) = 0 := by
      obtain ⟨c, hc⟩ := not_forall.1 (show ¬ ∀ c : ℤ, (I' c).card =
        if 1 ≤ c then colHeight (μ i) c else n - colHeight (μ i) c from hidx)
      have hcF : c ∈ F := by
        by_contra hn
        apply hc
        have h1 : I' c = ∅ := by rw [hI']; exact dif_neg hn
        have h2 := A1hw.isIndex_can (μ i) c
        rw [(hFi c hn).2 _ (A1hw.isIndex_can (μ i))] at h2
        rw [h1]
        exact h2
      refine Finset.prod_eq_zero hcF ?_
      by_contra hne
      exact hc (A0.pathWord_card hpi c _ i le_rfl _ hne)
    rw [hz, zero_mul, map_zero] at hpe
    simp at hpe
end Formalism.MainNotions.G.ColumnFamilies
