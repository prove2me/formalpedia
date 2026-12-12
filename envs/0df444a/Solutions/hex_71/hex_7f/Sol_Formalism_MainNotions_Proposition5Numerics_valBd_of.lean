-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.valBd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:31.963489+00:00
-- url     : https://prove2.me/submissions/9f21f09b-5514-480c-83b5-1abbeb45de66

import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Theorems.hex_6f.hex_92.Thm_Formalism_MainNotions_Proposition5Numerics_vb_arith1
import Theorems.hex_d4.hex_bc.Thm_Formalism_MainNotions_Proposition5Numerics_vb_arith2
import Theorems.hex_0a.hex_77.Thm_Formalism_MainNotions_Proposition5Numerics_tl_mem_letters
import Theorems.hex_a4.hex_a2.Thm_Formalism_CountingSumsFrames_ParamsIProof_margin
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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_34.hex_67.Thm_Formalism_MainNotions_G_Joints_valS_le_union
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr
import Theorems.hex_75.hex_52.Thm_Formalism_MainNotions_Proposition5Numerics_geZ_le
import Theorems.hex_57.hex_76.Thm_Formalism_MainNotions_Proposition5Numerics_lam_of_pre
import Theorems.hex_11.hex_02.Thm_Formalism_MainNotions_Proposition5Numerics_pre_chain
import Theorems.hex_b0.hex_25.Thm_Formalism_MainNotions_Proposition5Numerics_pre_chain_le
import Theorems.hex_90.hex_c4.Thm_Formalism_MainNotions_Proposition5Numerics_pre_link
import Theorems.hex_86.hex_54.Thm_Formalism_MainNotions_Proposition5Numerics_tl_pre_le
import Theorems.hex_a2.hex_28.Thm_Formalism_MainNotions_Proposition5Numerics_tl_pre_lt
import Theorems.hex_8c.hex_bb.Thm_Formalism_MainNotions_Proposition5Numerics_val_of_pre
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable (p : ℕ) {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (Fr : Frames n' r) (TT : Finset (Fin n')) (L₁ L₂ N₁ G' : ℕ) (deg d : Fin n' → ℕ) (Y : ℝ)
  (cP : ℕ) {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dPl dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
  (rho : TL J Dt.nL r × Fin (r + K) → ℕ) (No : MvPolynomial (TL J Dt.nL r × Fin K) O)
  (Go : MvPolynomial (ML J Dt.nL r × Fin r) O)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hM : MFH p Fr TT L₁ L₂ N₁ G' deg d Y (r + K) cP)
    (hH : MH p O Fr deg Y N₁ G' cP d Dt dPl dNo ka rho No Go) : ValBd p O Fr deg Y N₁ G' cP Dt ka No Go := by
  have hF := hM.frames
  have hV : Fr.Valid L₁ N₁ := hF.2.1
  have hr : 1 ≤ r := by
    have := hM.two_le_r
    omega
  unfold MH SignedChainDegreeCondition Tied NormTest at hH
  obtain ⟨⟨⟨hJ, hnL, hsgn, -, -, hnch, hchain, hth, hthL⟩, hc, hsl⟩, -, ⟨-, -, hNorm⟩, hY, -⟩ := hH
  obtain ⟨hYc, hYl⟩ := hY
  have hc0 : (0 : ℝ) ≤ (cP : ℝ) := Nat.cast_nonneg _
  unfold ValBd
  refine ⟨?_, ?_, ?_⟩
  · intro j u hu
    unfold pU
    by_cases hul : u ≤ Dt.nL j
    · have hi : u < Dt.nch j := by
        rw [hnch]
        omega
      have hpre := pre_chain Dt hV hr hnL hchain j ⟨u, hi⟩ hul
      apply val_of_pre Dt hV hsgn Go _ _ hpre
      refine geZ_le ?_ (hYc j ⟨u, hi⟩)
      rw [hth, hsl, hc]
      unfold tauU
      exact vb_arith1 _ _ _ hc0
    · have hm : r - 1 - (u - Dt.nL j) < r := by omega
      have hmm2 : r - 1 - (u - Dt.nL j) + 2 ≤ r := by omega
      have hu' : Dt.nL j + (r - 1 - (r - 1 - (u - Dt.nL j))) = u := by omega
      have hpre := pre_link Dt hV hr hnL j ⟨r - 1 - (u - Dt.nL j), hm⟩ hmm2
      simp only [hu'] at hpre
      apply val_of_pre Dt hV hsgn Go _ _ hpre
      have h1 := hYl j ⟨r - 1 - (u - Dt.nL j), hm⟩ hmm2
      have h2 := Formalism.MainNotions.G.Joints.valS_le_union Dt.modelLet (Dt.linkML j ⟨r - 1 - (u - Dt.nL j), hm⟩)
        {y : ML J Dt.nL r | ∃ m' : Fin r, (⟨r - 1 - (u - Dt.nL j), hm⟩ : Fin r) < m' ∧ y = ML.lab j m'}
        (by
          rintro _ ⟨m', -, rfl⟩
          rfl)
        (MvPolynomial.map (algebraMap O (KK O)) Go)
      have hs : (0 : ℝ) ≤ slU Fr p deg Y (r + K) Dt.nL j u := by
        have hx := tl_mem_letters hV hr hnL (⟨j, Sum.inr ⟨r - 1 - (u - Dt.nL j), hm⟩⟩ : TL J Dt.nL r)
        have hmg := hM.margin _ _ hx.1 hx.2
        have hpos : (tlPos Fr Dt.nL (⟨j, Sum.inr ⟨r - 1 - (u - Dt.nL j), hm⟩⟩ : TL J Dt.nL r)) =
            (j, posU Fr (Dt.nL j) (segZ j) u) := by
          simp only [tlPos, posTL, posU, if_neg (show ¬ u < Dt.nL j by omega)]
          congr 2
          omega
        rw [hpos] at hmg
        unfold slU
        have hcp : (0 : ℝ) ≤ 128 * (cP : ℝ) := by positivity
        have hmg' : (128 * (cP : ℝ)) ≤ ((sl p Fr deg Y (r + K) (segZ j) (posU Fr (Dt.nL j) (segZ j) u) : ℤ) : ℝ) := by
          exact_mod_cast hmg
        linarith
      intro k hk
      rw [hk] at h2
      obtain ⟨k', hk'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h2)
      rw [← hk'] at h2
      have h3 := h1 k' hk'.symm
      have h4 : k' ≤ k := WithTop.coe_le_coe.mp h2
      rw [hthL j _ hmm2, hc] at h3
      simp only [hu'] at h3
      unfold tauU
      have h5 := vb_arith2 (thStar Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) Dt.nL K ka j u)
        (slU Fr p deg Y (r + K) Dt.nL j u) (cP : ℝ) hs
      have h6 : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast h4
      linarith
  · intro j u hu
    unfold pU
    have hi : u + 1 < Dt.nch j := by
      rw [hnch]
      omega
    have hpre := pre_chain_le Dt hV hr hnL hchain j ⟨u + 1, hi⟩ u rfl hu
    apply val_of_pre Dt hV hsgn Go _ _ hpre
    refine geZ_le ?_ (hYc j ⟨u + 1, hi⟩)
    rw [hth, hsl, hc]
    unfold tauU
    exact vb_arith1 _ _ _ hc0
  · intro j u hu
    unfold pU
    exact ⟨lam_of_pre Dt hV hsgn No _ _ (tl_pre_lt hV hnL j u hu) _ (hNorm j u hu.le),
      lam_of_pre Dt hV hsgn No _ _ (tl_pre_le hV hnL j u hu) _ (hNorm j (u + 1) hu)⟩
end Formalism.MainNotions.Proposition5Numerics
