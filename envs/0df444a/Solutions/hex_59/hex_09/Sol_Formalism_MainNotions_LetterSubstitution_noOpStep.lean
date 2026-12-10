-- Prove2me | solution 1 for Formalism.MainNotions.LetterSubstitution.noOpStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:39.587694+00:00
-- url     : https://prove2.me/submissions/1594c855-f74f-414c-afa8-d9e35bb2a897

import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
import Definitions.hex_91.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_Lam1SPderivAndXMulLeAddIndicator
import Theorems.hex_f3.hex_96.Thm_Formalism_MainNotions_LetterSubstitution_lam1S_pderiv_and_X_mul_le_add_indicator
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_34.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_field
import Theorems.hex_ec.hex_6b.Thm_Formalism_MainNotions_LetterSubstitution_XXg_smul
import Theorems.hex_46.hex_6e.Thm_Formalism_MainNotions_LetterSubstitution_XXg_sum
import Theorems.hex_ae.hex_87.Thm_Formalism_MainNotions_LetterSubstitution_XXg_zero
import Theorems.hex_f7.hex_25.Thm_Formalism_MainNotions_LetterSubstitution_coeff_oneT
import Theorems.hex_02.hex_50.Thm_Formalism_MainNotions_LetterSubstitution_joint_dec
import Theorems.hex_02.hex_5b.Thm_Formalism_MainNotions_LetterSubstitution_oneT_eq_zero
import Theorems.hex_2f.hex_e6.Thm_Formalism_MainNotions_LetterSubstitution_oneT_mul
import Theorems.hex_87.hex_9e.Thm_Formalism_MainNotions_LetterSubstitution_planeCoeff_oneT
import Theorems.hex_21.hex_78.Thm_Formalism_MainNotions_LetterSubstitution_planeCoeff_sum
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f0.hex_b3.Thm_Formalism_MainNotions_TestSideWords_eeN_comm
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_TestSideWords_eeN_spec
import Theorems.hex_67.hex_2b.Thm_Formalism_MainNotions_TestSideWords_jointE_factor
import Theorems.hex_c1.hex_48.Thm_Formalism_MainNotions_TestSideWords_jointN_props
import Theorems.hex_8b.hex_45.Thm_P2M_Formalism_MainNotions_LetterSubstitution_planeCoeff_zero__56651ebe0670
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
namespace Formalism.MainNotions.LetterSubstitution
theorem _root_.solution : NoOpStep := by
  intro D p _ O _ _ _ _ r J n' _ _ K _ hSet hR Dt x0 b T hT d th thL G ka' e he hG nu
  have hee := fun i => (eeN_spec D K Dt i).1
  have hdec := fun i => (eeN_spec D K Dt i).2
  have hcomm := eeN_comm D K Dt hSet hR
  have hin0 : ∀ j u, 0 ≤ inN Dt.nL x0 j u := by
    intro j u
    unfold inN
    split_ifs <;> norm_num
  have hTb : ∀ (j : ZMod J) (u : ℕ) (z : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)),
      lam1S Dt.trueLet (NSet Dt.nL j u) (T z) ≤
        lam1S Dt.trueLet (NSet Dt.nL j u) z + ((inN Dt.nL x0 j u : ℤ) : WithBot ℤ) := by
    intro j u z
    have h3 := lam1S_pderiv_and_X_mul_le_add_indicator Dt.trueLet (NSet Dt.nL j u) x0 b z
    have hin : inN Dt.nL x0 j u = (if x0 ∈ NSet Dt.nL j u then 1 else 0 : ℤ) := rfl
    rw [hin]
    rcases hT with rfl | rfl | rfl
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2
  have hkill : ∀ (κ : (Σ j : ZMod J, Fin (Dt.nL j + r + 1)) → Fin K → ℤ)
      (i : Σ j : ZMod J, Fin (Dt.nL j + r + 1)),
      κ i 0 + inN Dt.nL x0 i.1 i.2.val < ka' i.1 i.2.val 0 →
      ∀ y, e (T (jointE (eeN D K Dt) κ y)) = 0 := by
    intro κ i hlt y
    set z := jointE (eeN D K Dt) κ y
    have hz : z ∈ isoSub (normE p K Dt i) (κ i) := (jointN_props D K Dt hSet hR κ).2.2.2 y i
    have hV := (Formalism.MainNotions.G.GLWeightTheory.valuation_field D).2 (KK O) (TL J Dt.nL r) Dt.trueLet K
      (NSet Dt.nL i.1 i.2.val) (eeN D K Dt i) (hee i)
    have hzb : lam1S Dt.trueLet (NSet Dt.nL i.1 i.2.val) z ≤ ((κ i 0 : ℤ) : WithBot ℤ) := by
      refine (hV.2 z (κ i 0)).2 (fun mu hmu => ?_)
      by_contra hne
      exact hmu ((hee i mu).2 (κ i) (fun h => hne (le_of_eq (congrFun h.symm 0))) z hz)
    have hwb : lam1S Dt.trueLet (NSet Dt.nL i.1 i.2.val) (T z) ≤
        ((κ i 0 + inN Dt.nL x0 i.1 i.2.val : ℤ) : WithBot ℤ) := by
      calc lam1S Dt.trueLet (NSet Dt.nL i.1 i.2.val) (T z)
          ≤ lam1S Dt.trueLet (NSet Dt.nL i.1 i.2.val) z + ((inN Dt.nL x0 i.1 i.2.val : ℤ) : WithBot ℤ) :=
            hTb i.1 i.2.val z
        _ ≤ ((κ i 0 : ℤ) : WithBot ℤ) + ((inN Dt.nL x0 i.1 i.2.val : ℤ) : WithBot ℤ) :=
            add_le_add hzb le_rfl
        _ = ((κ i 0 + inN Dt.nL x0 i.1 i.2.val : ℤ) : WithBot ℤ) := by norm_cast
    set w := T z
    have hw0 : eeN D K Dt i (ka' i.1 i.2.val) w = 0 := by
      by_contra hne
      exact absurd ((hV.2 w (κ i 0 + inN Dt.nL x0 i.1 i.2.val)).1 hwb _ hne) (not_le.mpr hlt)
    obtain ⟨Sw, hSw⟩ := joint_dec (normE p K Dt) (eeN D K Dt) hee hcomm hdec w
    rw [hSw (insert (fun i => ka' i.1 i.2.val) Sw) (Finset.subset_insert _ _), map_sum]
    refine Finset.sum_eq_zero (fun κ' _ => ?_)
    by_cases hk : κ' = fun i => ka' i.1 i.2.val
    · subst hk
      obtain ⟨rest, _, h2⟩ := jointE_factor hcomm (fun i => ka' i.1 i.2.val) i
      rw [h2]
      simp [hw0]
    · refine he.2 κ' hk _ ?_
      simp only [jIso, Submodule.mem_iInf]
      exact fun i' => (jointN_props D K Dt hSet hR κ').2.2.2 w i'
  have hJ : ∀ y : MvPolynomial (TL J Dt.nL r × Fin K) (KK O),
      ∃ Sy : Finset ((Σ j : ZMod J, Fin (Dt.nL j + r + 1)) → Fin K → ℤ),
        ∀ S', Sy ≤ S' → y = ∑ κ ∈ S', jointE (eeN D K Dt) κ y :=
    fun y => joint_dec (normE p K Dt) (eeN D K Dt) hee hcomm hdec y
  choose Sy hSy using hJ
  have hsplit : oneT (e * T) G =
      ∑ κ ∈ G.support.biUnion (fun mo => Sy (G.coeff mo)), oneT (e * T * jointE (eeN D K Dt) κ) G := by
    ext mo : 1
    rw [MvPolynomial.coeff_sum, coeff_oneT]
    simp only [coeff_oneT]
    by_cases hmo : mo ∈ G.support
    · conv_lhs => rw [hSy (G.coeff mo) _ (Finset.subset_biUnion_of_mem (fun mo => Sy (G.coeff mo)) hmo)]
      rw [map_sum]
      simp only [Module.End.mul_apply]
    · simp only [MvPolynomial.mem_support_iff, not_not] at hmo
      simp [hmo]
  rw [hsplit, planeCoeff_sum]
  refine XXg_sum Dt d th thL _ _ (fun κ _ => ?_)
  show XXg Dt d th thL (planeCoeff nu (oneT (e * T * jointE (eeN D K Dt) κ) G))
  let ka : ZMod J → ℕ → Fin K → ℤ := fun j u =>
    if h : u < Dt.nL j + r + 1 then κ ⟨j, ⟨u, h⟩⟩ else ka' j u
  have hka : (fun i : (Σ j : ZMod J, Fin (Dt.nL j + r + 1)) => ka i.1 i.2.val) = κ := by
    funext i
    obtain ⟨j, u⟩ := i
    exact dif_pos u.isLt
  by_cases hC : ∀ j u, ka' j u 0 ≤ ka j u 0 + inN Dt.nL x0 j u
  · have hP : IsJProj (normE p K Dt) {fun i => ka i.1 i.2.val} (jointE (eeN D K Dt) κ) := by
      rw [hka]
      exact (jointN_props D K Dt hSet hR κ).1
    have hX := hG ka hC (jointE (eeN D K Dt) κ) hP
    rw [oneT_mul, planeCoeff_oneT]
    exact XXg_sum Dt d th thL _ _ (fun nu' _ => XXg_smul Dt d th thL _ (hX nu'))
  · simp only [not_forall, not_le] at hC
    obtain ⟨j, u, hju⟩ := hC
    have hu : u < Dt.nL j + r + 1 := by
      by_contra hu
      have hk : ka j u = ka' j u := dif_neg hu
      rw [hk] at hju
      linarith [hin0 j u]
    have hki : κ ⟨j, ⟨u, hu⟩⟩ = ka j u := by
      show κ ⟨j, ⟨u, hu⟩⟩ = (if h : u < Dt.nL j + r + 1 then κ ⟨j, ⟨u, h⟩⟩ else ka' j u)
      rw [dif_pos hu]
    have hlt : κ ⟨j, ⟨u, hu⟩⟩ 0 + inN Dt.nL x0 j u < ka' j u 0 := by
      rw [hki]
      exact hju
    rw [oneT_eq_zero _ _ (fun mo => hkill κ ⟨j, ⟨u, hu⟩⟩ hlt (G.coeff mo)), planeCoeff_zero']
    exact XXg_zero Dt d th thL
end Formalism.MainNotions.LetterSubstitution
