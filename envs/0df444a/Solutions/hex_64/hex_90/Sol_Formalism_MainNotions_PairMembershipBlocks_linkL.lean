-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.linkL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:19.464679+00:00
-- url     : https://prove2.me/submissions/d0318001-784c-40fe-ae82-3aeaf86e67bc

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_e4.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MemTSetIff
import Theorems.hex_bb.hex_f2.Thm_Formalism_MainNotions_PairMembershipBlocks_valS_off
import Theorems.hex_ad.hex_10.Thm_Formalism_MainNotions_PairMembershipBlocks_PhiJ_nonW
import Theorems.hex_6b.hex_ca.Thm_Formalism_MainNotions_PairMembershipBlocks_PhiJ_w
import Theorems.hex_9e.hex_4f.Thm_Formalism_MainNotions_PairMembershipBlocks_mem_TSet_iff
import Theorems.hex_99.hex_ad.Thm_Formalism_MainNotions_PairMembershipBlocks_TSet_fst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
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
import Theorems.hex_ba.hex_74.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_valS_mul_ge
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_7d.hex_e6.Thm_Formalism_MainNotions_NormalSetCounting_NSet_lt
import Theorems.hex_a1.hex_e4.Thm_Formalism_MainNotions_NormalSetCounting_gT_posTL
import Theorems.hex_99.hex_31.Thm_Formalism_MainNotions_NormalSetCounting_trueLet_vec
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b4.hex_33.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G1_flt_valS_mul_ge
import Theorems.hex_2e.hex_2b.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G3_coeff_wCoeff
import Theorems.hex_25.hex_14.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G3_sum_wCoeff
import Theorems.hex_c9.hex_89.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G3_valS_wCoeff_ge
import Theorems.hex_91.hex_a2.Thm_Formalism_MainNotions_TraceSpectra_valAeval
import Theorems.hex_42.hex_9d.Thm_Formalism_MainNotions_TraceSpectra_valS_sum_ge
import Theorems.hex_6e.hex_57.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_w_lt_posU__1dabe32ef29a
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.TraceSpectra
  Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.TestSideWords.TwistedFiltration.G1
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution : LinkL := by
  intro p _ n' r _ _ O _ _ _ Fr L₁ N₁ hV hn J _ Dt hT hJ2 j mm hmm F hF dw hdeg th hth
  obtain ⟨hJ, hnL, hsgn, -, -, -⟩ := hT
  have hr : 1 ≤ r := NeZero.one_le
  have hmm' := mm.isLt
  set u := Dt.nL j + (r - 1 - mm.val) with hu
  have hul : u < Dt.nL j + r := by omega
  set w := wSet Fr (segZ j) with hwdef
  set Sz : Set ℤ := {y | y < posU Fr (Dt.nL j) (segZ j) u} with hSz
  have hwS : w ⊆ Sz := by
    rintro y ⟨m, rfl⟩
    have := m.isLt
    exact w_lt_posU' hV hr (segZ j) (Dt.nL j) (hnL j) _ u (by omega) hul
  have hun : (Sz \ w) ∪ w = Sz := Set.sdiff_union_of_subset hwS
  have hwv : ∀ l ∈ w, LZ.vec l = true := by
    rintro y ⟨m, rfl⟩
    have := m.isLt
    exact decide_eq_true (hV.2.2.2.2.1 _ _ (by omega)).2
  have hne : j - 1 ≠ j := by
    have : Fact (1 < J) := ⟨by omega⟩
    intro h
    exact one_ne_zero (sub_eq_self.1 h)
  have hPhi : ∀ H, PhiJ Fr Dt j H = aeval (fun v => PhiJ Fr Dt j (X v)) H := by
    intro H
    exact congrArg (fun φ : _ →ₐ[KK O] _ => φ H) (aeval_unique (PhiJ Fr Dt j))
  have hsum := sum_wCoeff w F
  have e := congrArg (PhiJ Fr Dt j) hsum
  rw [map_sum] at e
  rw [e]
  refine valS_sum_ge _ _ _ _ _ fun M hM => ?_
  rw [map_mul]
  simp only [Finset.mem_image] at hM
  obtain ⟨μ0, hμ0, rfl⟩ := hM

  have h0 : 0 ≤ valS Dt.trueLet (Dt.TSet j mm) (PhiJ Fr Dt j (monomial (μ0.filter (fun v => v.1 ∈ w)) 1)) := by
    have hs : PhiJ Fr Dt j (monomial (μ0.filter (fun v => v.1 ∈ w)) 1) ∈
        supported (KK O) {u : TL J Dt.nL r × Fin r | u.1.1 = j - 1} := by
      rw [hPhi, aeval_monomial, map_one, one_mul]
      refine Subalgebra.prod_mem _ fun v hv => Subalgebra.pow_mem _ ?_ _
      have hv' := (Finsupp.mem_support_iff.1 hv)
      rw [Finsupp.filter_apply] at hv'
      have hvw : v.1 ∈ w := by
        by_contra hc
        rw [if_neg hc] at hv'
        exact hv' rfl
      exact PhiJ_w Dt hV hnL j v.1 hvw v.2
    refine valS_off _ _ _ fun v hv hvT => ?_
    have h1 : v.1.1 = j - 1 := (mem_supported.1 hs) (Finset.mem_coe.2 hv)
    exact hne (h1.symm.trans (TSet_fst Dt hvT))

  have h1 := valS_wCoeff_ge LZ (Sz \ w) w hwv Set.disjoint_sdiff_left F dw hdeg th (by rw [hun]; exact hth)
    (μ0.filter (fun v => v.1 ∈ w))
  have hsup : wCoeff w (μ0.filter (fun v => v.1 ∈ w)) F ∈
      supported (KK O) {v : ℤ × Fin r | v.1 ∈ {y | y ∈ Fr.letters (segZ j) ∧ y ∉ w}} := by
    rw [mem_supported]
    intro v hv
    obtain ⟨ν, hν, hvν⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
    have hc := mem_support_iff.1 hν
    rw [coeff_wCoeff] at hc
    have hv' := Finsupp.mem_support_iff.1 hvν
    split_ifs at hc with hcond
    · have hvw : v.1 ∉ w := by
        intro hvw
        have h5 : (ν.filter (fun v => v.1 ∈ w)) v = 0 := by rw [hcond.1]; rfl
        rw [Finsupp.filter_apply, if_pos hvw] at h5
        exact hv' h5
      have hvF : v ∈ F.vars := (mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 hc, by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega⟩
      exact ⟨(mem_supported.1 hF) (Finset.mem_coe.2 hvF), hvw⟩
    · exact absurd rfl hc
  have h2 : valS LZ (Sz \ w) (wCoeff w (μ0.filter (fun v => v.1 ∈ w)) F) ≤
      valS Dt.trueLet (Dt.TSet j mm) (PhiJ Fr Dt j (wCoeff w (μ0.filter (fun v => v.1 ∈ w)) F)) := by
    rw [hPhi]
    refine valAeval (KK O) ℤ (TL J Dt.nL r) r LZ Dt.trueLet (Sz \ w) {y | y ∈ Fr.letters (segZ j) ∧ y ∉ w}
      (Dt.TSet j mm) (gT Fr Dt.nL) _ _ hsup ?_ ?_
    · rintro ⟨y, a⟩ ⟨hy, hyw⟩ hyS
      obtain ⟨s, hs, hX⟩ := PhiJ_nonW Dt hV hnL j y hy hyw
      have hg : gT Fr Dt.nL y = ⟨j, s⟩ := by rw [← hs, gT_posTL hV hnL]
      refine ⟨by simp only [hg]; exact hX a, ?_, ?_⟩
      · simp only [hg]
        rw [mem_TSet_iff, NSet_lt hV hnL j u hul s, hs]
        exact hyS.1
      · simp only [hg]
        rw [trueLet_vec Dt hV hsgn, hs]
    · rintro ⟨y, a⟩ ⟨hy, hyw⟩ hyS
      obtain ⟨s, hs, hX⟩ := PhiJ_nonW Dt hV hnL j y hy hyw
      simp only [hX a]
      refine X_mem_supported.2 ?_
      show (⟨j, s⟩ : TL J Dt.nL r) ∉ Dt.TSet j mm
      rw [mem_TSet_iff, NSet_lt hV hnL j u hul s, hs]
      intro hlt
      exact hyS ⟨hlt, hyw⟩
  have h3 := flt_valS_mul_ge Dt.trueLet (Dt.TSet j mm) (PhiJ Fr Dt j (monomial (μ0.filter (fun v => v.1 ∈ w)) 1))
    (PhiJ Fr Dt j (wCoeff w (μ0.filter (fun v => v.1 ∈ w)) F))
  refine le_trans ?_ h3
  calc ((th - dw : ℤ) : WithTop ℤ) = 0 + ((th - dw : ℤ) : WithTop ℤ) := (zero_add _).symm
    _ ≤ _ := add_le_add h0 (le_trans h1 h2)
end Formalism.MainNotions.PairMembershipBlocks
