-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.arithCondition_of_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:41:29.097393+00:00
-- url     : https://prove2.me/submissions/53d08826-93a9-4dc1-9e27-f2fcfdaabf2c

import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith
import Theorems.hex_d1.hex_9b.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_arith1
import Theorems.hex_f7.hex_0c.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_size_le_monomial_product
import Theorems.hex_63.hex_b3.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_forty_eight_bound_arith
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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3b.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entries_strictMono
import Theorems.hex_21.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entry_le_last
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone
import Theorems.hex_22.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_oldest_mem_segment_letters
import Theorems.hex_d5.hex_1b.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_deg_le
import Theorems.hex_af.hex_9d.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_oldest_far
import Theorems.hex_45.hex_16.Thm_Formalism_MainNotions_Pf14_flatDeg_bounds
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr
import Theorems.hex_5b.hex_10.Thm_Formalism_MainNotions_Proposition5Numerics_geom_inj_le
import Theorems.hex_7b.hex_fd.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_seg
import Theorems.hex_a3.hex_c5.Thm_Formalism_MainNotions_Proposition5Numerics_posU_fr
import Theorems.hex_c6.hex_d9.Thm_Formalism_MainNotions_Proposition5Numerics_seg_shift
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_62.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_fr__ff8d3385e0a7
import Theorems.hex_f0.hex_2c.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_mem__27085e17b3fc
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (C CLa : ℝ) (hC : 1 ≤ C) : RestArithStep C CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K _ _ hk
    F nb B hD
  obtain ⟨_, H, hF, _⟩ := hD
  have hB := hyps_basic hC H
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, h9, _, h11, h12⟩ := H
  obtain ⟨hTT, hV, hG, _⟩ := hF
  have hr1 : 1 ≤ r := by omega
  have ha0 : (0 : ℝ) ≤ a := by linarith [hB.two_le_a]
  refine ⟨?_, ?_⟩
  · by_contra hc
    have hJ1 : F.J = 1 := by have := hV.1; omega
    have e := hV.2.1 0 (r - 1)
    rw [hJ1] at e
    simp only [Nat.cast_one, zero_add] at e
    have g := hG 1
    simp only [sub_self] at g
    have m0 := frame_row_monotone F L₁ _ hV 0 (r - 1) (by omega)
    have h3G := h3.2.2.2
    omega
  intro E' l hl ga hga J _ Dt hS dPl dNo rho hb hlow jj mm hmm
  obtain ⟨t1, t2, _, t5, _, _⟩ := hS
  obtain ⟨s, hs⟩ := seg_shift hV t1 (jj - 1)
  rw [sub_add_cancel jj 1] at hs
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
  set q : ℝ := (p : ℝ)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq13 : q ≤ 1 / 3 := by
    rw [hq, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp3
  have hq1 : q < 1 := by linarith
  set g : ℕ := (F.fr (segZ jj) (r - 1) - F.fr (segZ jj - 1) (r - 1)).toNat with hg
  let t : Fin r → ℕ := fun m' => (F.fr (segZ jj - 1) (r - 1) - F.fr (segZ jj - 1) (r - 1 - m'.val)).toNat
  have ht : Function.Injective t := by
    intro u v huv
    have huv' : (F.fr (segZ jj - 1) (r - 1) - F.fr (segZ jj - 1) (r - 1 - u.val)).toNat =
        (F.fr (segZ jj - 1) (r - 1) - F.fr (segZ jj - 1) (r - 1 - v.val)).toNat := huv
    have l1 := frame_entry_le_last F L₁ _ hV (segZ jj - 1) (r - 1 - u.val) (by omega)
    have l2 := frame_entry_le_last F L₁ _ hV (segZ jj - 1) (r - 1 - v.val) (by omega)
    have hu := u.isLt
    have hv := v.isLt
    apply Fin.ext
    rcases lt_trichotomy u.val v.val with c | c | c
    · have := frame_entries_strictMono F L₁ _ hV (segZ jj - 1) (r - 1 - v.val) (r - 1 - u.val) (by omega) (by omega)
      omega
    · exact c
    · have := frame_entries_strictMono F L₁ _ hV (segZ jj - 1) (r - 1 - u.val) (r - 1 - v.val) (by omega) (by omega)
      omega

  have hterm : ∀ m' : Fin r, ((dPl ⟨jj - 1, Sum.inr m'⟩ -
      multideg (plMon F p hk Dt.nL (l.mapDomain (castV hk) + ga)) ⟨jj - 1, Sum.inr m'⟩ : ℕ) : ℝ) /
        (Dt.P (jj - 1) m' : ℝ) ≤ 2 * a * q ^ g * q ^ t m' := by
    intro m'
    have hd := Ar.deg_le F p hk Dt.nL hV hr1 t2 (G2d F (flatDeg lam0) E') l hl ga hga dPl dNo rho hb hlow
      ⟨jj - 1, Sum.inr m'⟩
    have htop := (posTL_seg F hV hr1 t2 (⟨jj - 1, Sum.inr m'⟩ : TL J Dt.nL r)).2.2
    have hG2 : G2d F (flatDeg lam0) E' (posOf n' (posTL F (⟨jj - 1, Sum.inr m'⟩ : TL J Dt.nL r))) ≤
        flatDeg lam0 (posOf n' (posTL F (⟨jj - 1, Sum.inr m'⟩ : TL J Dt.nL r))) := by
      unfold G2d
      rw [if_pos htop]
      exact Nat.sub_le _ _
    have hfd := (flatDeg_bounds (by have := hB.m_ge; omega) ha0 h5 _ (hTT ▸ htop)).2
    have s1 := hs (r - 1)
    have s2 := hs (r - 1 - m'.val)
    have hlowP : lowP F p (⟨jj - 1, Sum.inr m'⟩ : TL J Dt.nL r) = p ^ t m' := by
      show p ^ (F.fr (segZ (jj - 1)) (r - 1) - F.fr (segZ (jj - 1)) (r - 1 - m'.val)).toNat =
        p ^ (F.fr (segZ jj - 1) (r - 1) - F.fr (segZ jj - 1) (r - 1 - m'.val)).toNat
      congr 1
      omega
    have hP : Dt.P (jj - 1) m' = p ^ g := by
      unfold SignedChainData.P
      rw [t5, hg]
      congr 1
      omega
    rw [hlowP] at hd
    set nn : ℕ := dPl ⟨jj - 1, Sum.inr m'⟩ -
      multideg (plMon F p hk Dt.nL (l.mapDomain (castV hk) + ga)) ⟨jj - 1, Sum.inr m'⟩ with hnn
    have h3' : ((p ^ t m' * nn : ℕ) : ℝ) ≤ 2 * a := le_trans (by exact_mod_cast le_trans hd hG2) hfd
    push_cast at h3'
    have hpt : (0 : ℝ) < (p : ℝ) ^ t m' := by positivity
    have hn : (nn : ℝ) ≤ 2 * a * q ^ t m' := by
      rw [hq, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpt]
      linarith
    rw [hP]
    push_cast
    calc (nn : ℝ) / (p : ℝ) ^ g = nn * q ^ g := by rw [hq, inv_pow, div_eq_mul_inv]
      _ ≤ 2 * a * q ^ t m' * q ^ g := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 2 * a * q ^ g * q ^ t m' := by ring
  have hinv : (1 - q)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hA : 0 ≤ 2 * a * q ^ g := by positivity
  have hsum : dwB F hk Dt dPl (l.mapDomain (castV hk) + ga) jj ≤ 3 * a / (p : ℝ) ^ g := by
    unfold dwB
    calc _ ≤ ∑ m' : Fin r, 2 * a * q ^ g * q ^ t m' := Finset.sum_le_sum fun m' _ => hterm m'
      _ = 2 * a * q ^ g * ∑ m' : Fin r, q ^ t m' := by rw [Finset.mul_sum]
      _ ≤ 2 * a * q ^ g * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left (geom_inj_le t ht q hq0 hq1) hA
      _ ≤ 2 * a * q ^ g * (3 / 2) := mul_le_mul_of_nonneg_left hinv hA
      _ = 3 * a / (p : ℝ) ^ g := by rw [hq, inv_pow, div_eq_mul_inv]; ring

  have hi0 : r - 1 - mm.val < r := by omega
  have ex0 : posU F (Dt.nL jj) (segZ jj) (Dt.nL jj + (r - 1 - mm.val)) = F.fr (segZ jj) (r - 1 - mm.val) :=
    posU_fr' (Fr := F) _ _ _
  unfold slU
  rw [ex0]
  have hx := posU_mem' hV hr1 (segZ jj) ((F.LLset (segZ jj)).card + (r - 1 - mm.val)) (by omega)
  rw [posU_fr] at hx
  have hfar := Ar.oldest_far hV hr1 (segZ jj) (r - 1 - mm.val) hi0
  have hy := oldest_mem_segment_letters F L₁ _ hV hr1 (segZ jj) _ hx.1 hx.2
  unfold Frames.letters at hy
  simp only [Finset.mem_filter, Finset.mem_Icc] at hy
  set y : ℤ := F.oldest (segZ jj) (F.fr (segZ jj) (r - 1 - mm.val)) with hydef
  set Dd : ℕ := F.dist (segZ jj) y with hDd
  have hDd' : Dd = (F.fr (segZ jj) (r - 1) - y).toNat := rfl
  have hdeg := (flatDeg_bounds (by have := hB.m_ge; omega) ha0 h5 _ (hTT ▸ hy.2)).1
  have hPD : (0 : ℝ) < (p : ℝ) ^ Dd := by positivity
  have hBoe : Bo p F (flatDeg lam0) (segZ jj) (F.fr (segZ jj) (r - 1 - mm.val)) =
      (flatDeg lam0 (posOf n' y) : ℝ) / (p : ℝ) ^ Dd := rfl
  set Bv : ℝ := Bo p F (flatDeg lam0) (segZ jj) (F.fr (segZ jj) (r - 1 - mm.val)) with hBv
  have hBo0 : 0 ≤ Bv := by rw [hBoe]; positivity
  have hBoa : a ≤ Bv * (p : ℝ) ^ Dd := by rw [hBoe, div_mul_cancel₀ _ hPD.ne']; exact hdeg
  have hpow : (p : ℝ) ^ Dd * (p : ℝ) ^ (L₁ + 1) ≤ (p : ℝ) ^ g := by
    rw [← pow_add]
    apply pow_le_pow_right₀ hp1
    omega
  have hkk : ((r + K : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hk]
  have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hNN : (1 : ℝ) ≤ (TT.card : ℝ) := by exact_mod_cast hB.N_pos
  have hY2 := hB.two_le_Y
  have hY0 : (0 : ℝ) < Y := by linarith
  have hden : 0 < Y * ((r + K : ℕ) : ℝ) ^ 2 := by rw [hkk]; positivity
  have hQ1 : (1 : ℝ) ≤ (p : ℝ) ^ goodG' r de h x := one_le_pow₀ hp1
  have hQ0 : (0 : ℝ) < (p : ℝ) ^ goodG' r de h x := by linarith
  have hcS : (1 : ℝ) ≤ (cStar : ℝ) := by exact_mod_cast (by omega : 1 ≤ cStar)
  have hsz := le_trans (Ar.size_le_monomial_product C ((m + 1 : ℕ) : ℝ) r TT.card ((p : ℝ) ^ goodG' r de h x) cStar
    ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp) Y hC hk1 hrr hNN hQ1 hcS (by positivity) hY0.le) h12
  have hDG : Dd ≤ goodG' r de h x := by
    have g1 := hG (segZ jj)
    have g2 := frame_row_monotone F L₁ _ hV (segZ jj - 1) (r - 1) (by omega)
    omega
  have hX1 : (1 : ℝ) ≤ Bv / (Y * ((r + K : ℕ) : ℝ) ^ 2) := by
    rw [le_div_iff₀ hden, one_mul, hkk]
    have c1 : (p : ℝ) ^ Dd ≤ (p : ℝ) ^ goodG' r de h x := pow_le_pow_right₀ hp1 hDG
    have c2 : Bv * (p : ℝ) ^ Dd ≤ Bv * (p : ℝ) ^ goodG' r de h x := mul_le_mul_of_nonneg_left c1 hBo0
    exact le_of_mul_le_mul_right (by linarith) hQ0
  have f1 : (1 : ℤ) ≤ sl p F (flatDeg lam0) Y (r + K) (segZ jj) (F.fr (segZ jj) (r - 1 - mm.val)) := by
    unfold sl
    exact Int.le_floor.2 (by rw [Int.cast_one]; exact hX1)
  have f2 : Bv / (Y * ((r + K : ℕ) : ℝ) ^ 2) <
      (sl p F (flatDeg lam0) Y (r + K) (segZ jj) (F.fr (segZ jj) (r - 1 - mm.val)) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have f1' : (1 : ℝ) ≤ (sl p F (flatDeg lam0) Y (r + K) (segZ jj) (F.fr (segZ jj) (r - 1 - mm.val)) : ℝ) := by
    exact_mod_cast f1
  have h48 : 48 * (Y * ((r + K : ℕ) : ℝ) ^ 2) ≤ (p : ℝ) ^ (L₁ + 1) := by
    rw [hkk]
    have z1 : (p : ℝ) ^ ((L₁ : ℤ) - 1) ≤ (p : ℝ) ^ ((L₁ + 1 : ℕ) : ℤ) :=
      zpow_le_zpow_right₀ hp1 (by push_cast; omega)
    rw [zpow_natCast] at z1
    exact Ar.forty_eight_bound_arith Y _ _ _ hY2 hk1 hNN (le_trans h9 z1)
  exact Ar.arith1 _ a Bv _ ((p : ℝ) ^ g) ((p : ℝ) ^ (L₁ + 1)) ((p : ℝ) ^ Dd) _ (by positivity) (by positivity) hden hBo0
    ha0 hsum hBoa hpow h48 (by linarith)
end Formalism.MainNotions.PairMembershipBlocks
