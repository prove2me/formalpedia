-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.slack_bound_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:15.599615+00:00
-- url     : https://prove2.me/submissions/b047a3f1-743b-4a3f-9637-090a0ae5e8e3

import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Theorems.hex_fc.hex_ce.Thm_Formalism_MainNotions_Proposition5Numerics_Bo_ge
import Theorems.hex_c6.hex_d9.Thm_Formalism_MainNotions_Proposition5Numerics_seg_shift
import Theorems.hex_c5.hex_42.Thm_Formalism_MainNotions_Proposition5Numerics_dLL_le
import Theorems.hex_ea.hex_e9.Thm_Formalism_MainNotions_Proposition5Numerics_slack_bound_real
import Theorems.hex_1e.hex_79.Thm_Formalism_MainNotions_Proposition5Numerics_posU_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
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
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_88.hex_3e.Thm_Formalism_MainNotions_Pf14_fr_le_last
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ}
  {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hF : FramesOK TT L₁ L₂ N₁ G' Fr) (hr : 2 ≤ r) (hp : 3 ≤ p) (hL : L₁ ≤ L₂) (deg : Fin n' → ℕ) (Y : ℝ)
    (k mS : ℕ) (K : ℕ) [NeZero K] (Dt : SignedChainData p O r J) (dPl : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
    (hT : Tied Fr p deg Y k mS K Dt dPl ka) (cPr : ℝ) (hc : Dt.c = cPr) (hc0 : 0 ≤ cPr)
    (hsl : ∀ j (i : Fin (Dt.nch j)), Dt.sl j i = 3 / 8 * slU Fr p deg Y k Dt.nL j i.val)
    (a : ℝ) (ha : 0 ≤ a) (hdeg : ∀ s ∈ Fr.TT, a ≤ (deg s : ℝ))
    (hd : ∀ x, (lowP Fr p x : ℝ) * (Dt.d x : ℝ) ≤ 2 * a)
    (hII5 : ∀ (Dd : ℕ) (Qj dj B : ℝ), (p : ℝ) ^ Dd ≤ Formalism.CountingSumsFrames.QII p G' → 1 ≤ Qj → Qj ≤ Formalism.CountingSumsFrames.QII p G' →
      dj ≤ 3 * a * (p : ℝ) ^ (-(Dd : ℤ) - L₁ - 1) → a / ((p : ℝ) ^ Dd * Qj) ≤ B →
      r * dj / Qj ≤ 3 * r * (p : ℝ) ^ (-(L₁ : ℤ) - 1) * B ∧
        3 * r * (p : ℝ) ^ (-(L₁ : ℤ) - 1) * B ≤ Formalism.CountingSumsFrames.slII Y k B / 8)
    (hII0 : ∀ B : ℝ, a / Formalism.CountingSumsFrames.QII p G' ≤ B → 100 * (r : ℝ) ^ 2 * cPr ≤ Formalism.CountingSumsFrames.slII Y k B) :
    Dt.Hyp 26 := by
  have hV := hF.2.1
  have hG := hF.2.2.1
  have hr1 : 1 ≤ r := by omega
  have hnL := hT.2.1
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  intro j m i
  obtain ⟨s, hs⟩ := seg_shift hV hT.1 j
  have hsl' : Dt.sl (j + 1) i = 3 / 8 * slU Fr p deg Y k Dt.nL (j + 1) i.val := hsl (j + 1) i
  have hi0 := i.isLt
  have hnch := hT.2.2.2.2.2.1 (j + 1)
  have hnL1 := hnL (j + 1)
  have hgP := hT.2.2.2.2.1 j m
  set jj := segZ j with hjj
  set jj' := segZ (j + 1) with hjj'
  have a0 := fr_le_last hV jj (show 0 < r by omega)
  have a1 := fr_le_last hV (jj + 1) (show 0 < r by omega)
  have a2 := hV.2.2.2.1 jj
  have b0 := fr_le_last hV jj' (show 0 < r by omega)
  have b1 := fr_le_last hV (jj' - 1) (show 0 < r by omega)
  have b2 := hV.2.2.2.1 (jj' - 1)
  simp only [sub_add_cancel] at b2
  set Dd := Fr.dist jj (Fr.fr jj 0) with hDd
  set g := (Fr.fr (jj + 1) (r - 1) - Fr.fr jj (r - 1)).toNat with hg
  set E := (Fr.fr jj' (r - 1) - Fr.fr (jj' - 1) 0).toNat with hE
  have hDdz : (Dd : ℤ) = Fr.fr jj (r - 1) - Fr.fr jj 0 := by
    simp only [hDd, Frames.dist]; omega
  have hgz : (g : ℤ) = Fr.fr (jj + 1) (r - 1) - Fr.fr jj (r - 1) := by simp only [hg]; omega
  have hEz : (E : ℤ) = Fr.fr jj' (r - 1) - Fr.fr (jj' - 1) 0 := by simp only [hE]; omega
  have hEq : Dd + g = E := by
    have e1 := (hs (r - 1)).1
    have e2 := (hs 0).2
    omega
  have hDdG : Dd ≤ G' := by
    have := hG jj
    have := fr_le_last hV (jj - 1) (show 0 < r by omega)
    have := hV.2.2.2.1 (jj - 1)
    simp only [sub_add_cancel] at this
    omega
  have hgG : g ≤ G' := by
    have := hG (jj + 1)
    simp only [add_sub_cancel_right] at this
    omega
  have hEG : E ≤ G' := by
    have := hG jj'
    omega
  have hP : (Dt.P j m : ℝ) = (p : ℝ) ^ g := by
    simp only [SignedChainData.P]
    rw [hgP]
    push_cast
    rfl
  have hi : i.val ≤ (Fr.LLset jj').card := by omega
  obtain ⟨hxl, hxW⟩ := posU_mem hV hr1 jj' i.val hi
  set x := posU Fr (Fr.LLset jj').card jj' i.val with hx
  set B := Bo p Fr deg jj' x with hB
  have hBge : a / (p : ℝ) ^ E ≤ B := Bo_ge hV hr1 p (by omega) deg a hdeg jj' x hxl hxW
  have hslB : Dt.sl (j + 1) i = 3 / 8 * Formalism.CountingSumsFrames.slII Y k B := by
    rw [hsl']
    congr 1
    simp only [slU]
    rw [hnL1]
    rfl
  have hQII : Formalism.CountingSumsFrames.QII p G' = (p : ℝ) ^ G' := rfl
  have hDdQ : (p : ℝ) ^ Dd ≤ Formalism.CountingSumsFrames.QII p G' := by rw [hQII]; exact pow_le_pow_right₀ hpR hDdG
  have hQ1 : 1 ≤ (p : ℝ) ^ g := one_le_pow₀ hpR
  have hQQ : (p : ℝ) ^ g ≤ Formalism.CountingSumsFrames.QII p G' := by rw [hQII]; exact pow_le_pow_right₀ hpR hgG
  have hdj := dLL_le hF hr1 hp hL Dt hnL a ha hd j
  have hB5 : a / ((p : ℝ) ^ Dd * (p : ℝ) ^ g) ≤ B := by
    rw [← pow_add, hEq]; exact hBge
  obtain ⟨h5a, h5b⟩ := hII5 Dd ((p : ℝ) ^ g) (Dt.dLL j) B hDdQ hQ1 hQQ hdj hB5
  have hB0 : a / Formalism.CountingSumsFrames.QII p G' ≤ B := by
    refine le_trans ?_ hBge
    rw [hQII]
    exact div_le_div_of_nonneg_left ha (pow_pos hp0 _) (pow_le_pow_right₀ hpR hEG)
  have h0 := hII0 B hB0
  show (r : ℝ) * (Dt.dLL j : ℝ) / (Dt.P j m : ℝ) + 26 * (r : ℝ) * Dt.c ≤ Dt.sl (j + 1) i
  rw [hslB, hc, hP]
  have key := slack_bound_real r ((r : ℝ) * (Dt.dLL j : ℝ) / (p : ℝ) ^ g) cPr (Formalism.CountingSumsFrames.slII Y k B)
    (h5a.trans h5b) h0 hr hc0
  linarith
end Formalism.MainNotions.Proposition5Numerics
