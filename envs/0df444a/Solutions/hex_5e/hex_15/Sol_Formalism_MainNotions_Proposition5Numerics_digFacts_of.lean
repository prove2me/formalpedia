-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.digFacts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:00:20.382532+00:00
-- url     : https://prove2.me/submissions/82af9705-42a0-4072-938a-d7c61f27ab2a

import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Theorems.hex_0a.hex_a2.Thm_Formalism_MainNotions_Proposition5Numerics_asm_eq_sum
import Theorems.hex_32.hex_71.Thm_Formalism_MainNotions_Proposition5Numerics_levImg_coeff_bigM
import Theorems.hex_d6.hex_1e.Thm_Formalism_MainNotions_Proposition5Numerics_expFact_bigM_Q
import Theorems.hex_1c.hex_0b.Thm_Formalism_MainNotions_Proposition5Numerics_classOf_left
import Theorems.hex_5f.hex_18.Thm_Formalism_MainNotions_Proposition5Numerics_classOf_right
import Theorems.hex_ad.hex_d3.Thm_Formalism_MainNotions_Proposition5Numerics_sum_coords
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
import Theorems.hex_ff.hex_87.Thm_Formalism_L2_G_Model_TS_fockR_monomial
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_a4.hex_65.Thm_Formalism_MainNotions_Proposition5Numerics_eq_bigM
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_Proposition5Numerics_fockR_monomial
import Theorems.hex_d3.hex_5d.Thm_Formalism_MainNotions_Proposition5Numerics_fockR_sum
import Theorems.hex_3f.hex_d4.Thm_Formalism_MainNotions_Proposition5Numerics_lowP_pos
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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution [CharZero (KK O)] (hp : 0 < p)
    (hinj : Function.Injective fun x : TL J nL r => posOf n' (posTL Fr x))
    (hsurj : ∀ s ∈ Fr.TT, ∃ x : TL J nL r, posOf n' (posTL Fr x) = s)
    (d : Fin n' → ℕ) (hd : ∀ s, s ∉ Fr.TT → d s = 0) : DigFacts Fr p O hk nL d := by
  intro G hG
  have hdeg : ∀ mo ∈ G.support, ∀ s, multideg mo s = d s := fun mo hmo =>
    (MvPolynomial.mem_restrictSupport_iff (KK O)).1 hG hmo
  have hz : ∀ mo ∈ G.support, ∀ w, w ∉ Set.range (tvar Fr hk nL) → mo w = 0 := by
    rintro mo hmo ⟨s, c⟩ hw
    by_cases hs : s ∈ Fr.TT
    · obtain ⟨x, hx⟩ := hsurj s hs
      exact absurd ⟨(x, Fin.cast hk c), by simp [tvar, hx]⟩ hw
    · have h1 := hdeg mo hmo s
      rw [hd s hs] at h1
      exact (Finset.sum_eq_zero_iff.1 h1) c (Finset.mem_univ _)
  refine ⟨?_, ?_, ?_⟩
  · intro rho dPl dNo hrho A hA N hN
    rw [asm_eq_sum, fockR_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bp hbp => ?_
    rw [fockR_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bn hbn => ?_
    have h1 : ∀ x, multideg bp x = dPl x := (MvPolynomial.mem_restrictSupport_iff (KK O)).1 hA hbp
    have h2 : ∀ x, multideg bn x = dNo x := (MvPolynomial.mem_restrictSupport_iff (KK O)).1 hN hbn
    rw [fockR_monomial, levImg_coeff_bigM hp hinj G hz rho hrho dPl dNo bp bn h1 h2]
    have hc := congrArg (fun q : ℚ => (q : KK O)) (expFact_bigM_Q (p := p) (hk := hk) hinj rho dPl dNo bp bn h1 h2)
    simp only [Rat.cast_mul, Rat.cast_natCast] at hc
    rw [hc]
    ring
  · intro rho dPl dNo bp
    unfold levImg
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun mo hmo => ?_
    rw [coeff_monomial]
    split_ifs
    · unfold Pol
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro b hb
      have hb' := MvPolynomial.support_monomial_subset hb
      rw [Finset.mem_singleton] at hb'
      subst hb'
      intro x
      exact (Finset.mem_filter.1 hmo).2.2.2 x
    · exact Submodule.zero_mem _
  · intro mo hmo
    have hlow : InLow Fr p hk nL (classOf Fr p hk nL mo) mo :=
      ⟨fun x a => (classOf_left Fr p hk nL mo x a).symm, fun x b => (classOf_right Fr p hk nL mo x b).symm⟩
    have hrho : ∀ x c, classOf Fr p hk nL mo (x, c) < lowP Fr p x := by
      intro x c
      refine Fin.addCases (fun a => ?_) (fun b => ?_) c
      · rw [classOf_left]; exact Nat.mod_lt _ (lowP_pos hp x)
      · rw [classOf_right]; exact Nat.mod_lt _ (lowP_pos hp x)
    have heq := eq_bigM hinj (classOf Fr p hk nL mo) mo (hz mo hmo) hlow
    refine ⟨⟨hrho, fun x => ?_⟩, ?_, fun x => rfl, fun x => rfl, ?_⟩
    · rw [← hdeg mo hmo, sum_coords Fr hk nL mo x, Fin.sum_univ_add]
      simp only [classOf_left, classOf_right]
      unfold blkPl blkNo
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have e1 : ∑ a : Fin r, mo (plVar Fr hk nL x a) =
          ∑ a : Fin r, (mo (plVar Fr hk nL x a) % lowP Fr p x + lowP Fr p x * (mo (plVar Fr hk nL x a) / lowP Fr p x)) :=
        Finset.sum_congr rfl fun a _ => (Nat.mod_add_div _ _).symm
      have e2 : ∑ b : Fin K, mo (noVar Fr hk nL x b) =
          ∑ b : Fin K, (mo (noVar Fr hk nL x b) % lowP Fr p x + lowP Fr p x * (mo (noVar Fr hk nL x b) / lowP Fr p x)) :=
        Finset.sum_congr rfl fun b _ => (Nat.mod_add_div _ _).symm
      rw [e1, e2, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    · have h := levImg_coeff_bigM hp hinj G hz (classOf Fr p hk nL mo) hrho (blkPl Fr p hk nL mo) (blkNo Fr p hk nL mo)
        (plMon Fr p hk nL mo) (noMon Fr p hk nL mo) (fun x => rfl) (fun x => rfl)
      rw [← heq] at h
      exact h
    · have h := expFact_bigM_Q (p := p) (hk := hk) hinj (classOf Fr p hk nL mo) (blkPl Fr p hk nL mo) (blkNo Fr p hk nL mo)
        (plMon Fr p hk nL mo) (noMon Fr p hk nL mo) (fun x => rfl) (fun x => rfl)
      rw [← heq] at h
      exact h
end Formalism.MainNotions.Proposition5Numerics
