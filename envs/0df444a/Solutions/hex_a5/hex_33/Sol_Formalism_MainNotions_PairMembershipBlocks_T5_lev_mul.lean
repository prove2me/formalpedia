-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.lev_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:48:41.233762+00:00
-- url     : https://prove2.me/submissions/2ad1c575-ef12-4263-8664-1c99240fbb3e

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Theorems.hex_13.hex_1a.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_tens_add_left
import Theorems.hex_f9.hex_53.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_tens_add_right
import Theorems.hex_56.hex_02.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_tens_zero_left
import Theorems.hex_47.hex_a7.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_tens_zero_right
import Theorems.hex_54.hex_eb.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_compD_add
import Theorems.hex_09.hex_c2.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_compD_zero
import Theorems.hex_70.hex_17.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_add_expand
import Theorems.hex_e5.hex_08.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_monomialSubstitution_add
import Theorems.hex_9f.hex_a3.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_levN_add
import Theorems.hex_83.hex_2d.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_monomialSubstitution_zero
import Theorems.hex_d9.hex_f4.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_levN_zero
import Theorems.hex_64.hex_1d.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_lev_term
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution (hp : 0 < p) (base : TV n' (m + 1) →₀ ℕ) (P Q : MvPolynomial (TV n' (m + 1)) (KK O))
    (hP : ∀ a ∈ P.support, ∃ d, LowDiv Fr p hk nL d ∧ (∀ x c, d (noVar Fr hk nL x c) = 0) ∧ a = base + d)
    (hQ : ∀ b ∈ Q.support, LowDiv Fr p hk nL b ∧ ∀ x a, b (plVar Fr hk nL x a) = 0)
    (hbase : ∀ x c, base (noVar Fr hk nL x c) < lowP Fr p x)
    (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ) :
    levImg Fr p hk nL rho dPl dNo (P * Q) =
      if InLow Fr p hk nL rho base then
        tens (compD dPl (levP Fr p hk nL P)) (compD dNo (levN Fr p hk nL Q))
      else 0 := by
  have hL : levImg Fr p hk nL rho dPl dNo (P * Q) = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      levImg Fr p hk nL rho dPl dNo (monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
    rw [add_expand (fun X => levImg Fr p hk nL rho dPl dNo (X * Q)) (by simp [levImg_zero])
      (fun x y => by simp only [add_mul, levImg_add]) P]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact add_expand (fun Y => levImg Fr p hk nL rho dPl dNo (monomial a (P.coeff a) * Y)) (by simp [levImg_zero])
      (fun x y => by simp only [mul_add, levImg_add]) Q
  have hR : tens (compD dPl (levP Fr p hk nL P)) (compD dNo (levN Fr p hk nL Q)) = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      tens (compD dPl (levP Fr p hk nL (monomial a (P.coeff a))))
        (compD dNo (levN Fr p hk nL (monomial b (Q.coeff b)))) := by
    rw [add_expand (fun X => tens (compD dPl (levP Fr p hk nL X)) (compD dNo (levN Fr p hk nL Q)))
      (by simp only [monomialSubstitution_zero, compD_zero, tens_zero_left])
      (fun x y => by simp only [monomialSubstitution_add, compD_add, tens_add_left]) P]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact add_expand (fun Y => tens (compD dPl (levP Fr p hk nL (monomial a (P.coeff a))))
      (compD dNo (levN Fr p hk nL Y))) (by simp only [levN_zero, compD_zero, tens_zero_right])
      (fun x y => by simp only [levN_add, compD_add, tens_add_right]) Q
  have hterm : ∀ a ∈ P.support, ∀ b ∈ Q.support,
      levImg Fr p hk nL rho dPl dNo (monomial a (P.coeff a) * monomial b (Q.coeff b)) =
        if InLow Fr p hk nL rho base then
          tens (compD dPl (levP Fr p hk nL (monomial a (P.coeff a))))
            (compD dNo (levN Fr p hk nL (monomial b (Q.coeff b))))
        else 0 := by
    intro a ha b hb
    obtain ⟨d, hd, hd0, rfl⟩ := hP a ha
    exact lev_term Fr p hk nL hp base d b hd hd0 (hQ b hb).1 (hQ b hb).2 hbase rho dPl dNo _ _
  rw [hL]
  split_ifs with h
  · rw [hR]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hterm a ha b hb, if_pos h]
  · refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [hterm a ha b hb, if_neg h]
end Formalism.MainNotions.PairMembershipBlocks.T5
