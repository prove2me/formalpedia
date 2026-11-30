-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_equal_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:13.854414+00:00
-- url     : https://prove2.me/submissions/1848bbc2-a295-40e8-bcbe-f2ad8f9a921b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_05.hex_a6.Thm_Formalism_MainNotions_BridgeLemma_q_hs_add_le
import Theorems.hex_31.hex_86.Thm_Formalism_MainNotions_BridgeLemma_q_five_le_k
import Theorems.hex_16.hex_fc.Thm_Formalism_MainNotions_BridgeLemma_q_M_ge
import Theorems.hex_ce.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_typed_places_factor_bounds
import Theorems.hex_a3.hex_88.Thm_Formalism_MainNotions_BridgeLemma_q_Gam_eq
import Theorems.hex_36.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_q_Dst_pos
import Theorems.hex_24.hex_79.Thm_Formalism_MainNotions_BridgeLemma_q_const
import Theorems.hex_17.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_q_split
import Theorems.hex_5b.hex_43.Thm_Formalism_MainNotions_BridgeLemma_q_gen_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (X : TermTie D) (C' Cl Cg cb Cu cT CT C0 cL cN CN CE : ℝ) :
    FrobeniusProjectedBounds.HodgeTateFromSandwich D large₂ X C' Cl Cg cb Cu cT CT C0 cL cN CN CE := by
  rintro ⟨hcL, hcN, hCN, hCE, hCG⟩ ⟨h1, h2, h4, h5, h6⟩ ha hH u
  rw [q_split hH h1 ha u]
  have g1 := h5 hH u u
  have g2 := q_gen_le hH h2 h4 h6 ha u
  obtain ⟨hf0, hf2⟩ := typed_places_factor_bounds D large₂ hH
  have hD := q_Dst_pos D
  set Q := FrobeniusProjectedBounds.du D u ^ 2 / FrobeniusProjectedBounds.Dst D with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set M := (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L with hM
  have hk := q_five_le_k D
  have hlog : 0 ≤ Real.log (D.R.k : ℝ) := Real.log_nonneg (by linarith)
  have hfp : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  set a1 := Real.exp (-(cN * FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D))) with ha1
  set a2 := (2 : ℝ) ^ (-(FrobeniusProjectedBounds.kR D - 2 * FrobeniusProjectedBounds.rR D - 5)) with ha2
  set a3 := Real.exp (-(cL * FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D))) with ha3
  have b1 : a1 ≤ 1 := by
    rw [ha1, Real.exp_le_one_iff]
    unfold FrobeniusProjectedBounds.kR FrobeniusProjectedBounds.fR
    have : 0 ≤ cN * (D.R.k : ℝ) * D.R.f * Real.log (D.R.k : ℝ) := by positivity
    linarith
  have b3 : a3 ≤ 1 := by
    rw [ha3, Real.exp_le_one_iff]
    unfold FrobeniusProjectedBounds.kR FrobeniusProjectedBounds.fR
    have : 0 ≤ cL * (D.R.k : ℝ) * D.R.f * Real.log (D.R.k : ℝ) := by positivity
    linarith
  have b2 : a2 ≤ 1 := by
    rw [ha2]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    unfold FrobeniusProjectedBounds.kR FrobeniusProjectedBounds.rR
    have hn : 2 * D.R.rS + 5 ≤ D.R.k := by
      obtain ⟨t, ht⟩ := D.R.m_even
      have h3 := D.R.m_add_three_le_k
      have h4 := D.R.two_le_m
      simp only [Ranks.rS]
      omega
    have : (2 : ℝ) * D.R.rS + 5 ≤ D.R.k := by exact_mod_cast hn
    linarith
  have b2' : 0 ≤ a2 := by rw [ha2]; positivity
  have key := q_const (M := M) (mx := max CE CN) (CN := CN) (CE := CE) (CG := large₂.CGam) (a1 := a1) (a2 := a2) (a3 := a3)
    (f3 := f3G D) (q_M_ge D large₂) (le_max_right _ _) (le_max_left _ _) (le_trans hCE (le_max_left _ _)) hCG b1 b2' b2
    (Real.exp_pos _).le b3 hf0 hf2
  have eN : Real.exp (CN * FrobeniusProjectedBounds.mR D ^ 5 * FrobeniusProjectedBounds.fR D * large₂.sc.L) = Real.exp (CN * M) := by
    unfold FrobeniusProjectedBounds.mR FrobeniusProjectedBounds.fR; rw [hM]; congr 1; ring
  have eE : Real.exp (CE * FrobeniusProjectedBounds.mR D ^ 5 * FrobeniusProjectedBounds.fR D * large₂.sc.L) = Real.exp (CE * M) := by
    unfold FrobeniusProjectedBounds.mR FrobeniusProjectedBounds.fR; rw [hM]; congr 1; ring
  have eG : FrobeniusProjectedBounds.Gam D = Real.exp (large₂.CGam * M) := by
    rw [q_Gam_eq D large₂, hM]; congr 1; ring
  rw [eN] at g1
  rw [eE] at g2
  have g1' : hsNormSq (KOf D.s u u (famNG D.s)) ≤ (a1 + a2 * Real.exp (CN * M)) * Q := by
    refine le_trans g1 (le_of_eq ?_)
    rw [hQ]; ring
  have g2' : hsNormSq (KOf D.s u u (famG D.s)) ≤ (f3G D * (a3 + Real.exp (CE * M))) * Q := by
    refine le_trans g2 (le_of_eq ?_)
    rw [hQ]; ring
  calc hsNormSq (KOf D.s u u (famNG D.s) + KOf D.s u u (famG D.s))
      ≤ 2 * hsNormSq (KOf D.s u u (famNG D.s)) + 2 * hsNormSq (KOf D.s u u (famG D.s)) := q_hs_add_le _ _
    _ ≤ (2 * (a1 + a2 * Real.exp (CN * M)) + 2 * (f3G D * (a3 + Real.exp (CE * M)))) * Q := by nlinarith
    _ ≤ Real.exp (large₂.CGam * M) * Q := mul_le_mul_of_nonneg_right key hQ0
    _ = FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u ^ 2 / FrobeniusProjectedBounds.Dst D := by rw [eG, hQ]; ring
end Formalism.MainNotions.BridgeLemma
