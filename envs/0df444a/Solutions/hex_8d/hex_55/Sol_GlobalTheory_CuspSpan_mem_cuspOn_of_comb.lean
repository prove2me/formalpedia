-- Prove2me | solution 1 for GlobalTheory.CuspSpan.mem_cuspOn_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:18.360818+00:00
-- url     : https://prove2.me/submissions/e734a0d8-b9d0-42bf-98a7-0ef9769b94d9

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightInvertiblePair
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_48.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonempty
import Definitions.hex_e5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnectedStatement
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLinearlyDisjointSpan
import Definitions.hex_cf.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_CuspFormWeightReduction
import Definitions.hex_b2.hex_ff.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicReductionSpan
import Definitions.hex_07.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_VanishingSectionsToroidalFlagIndependent
import Definitions.hex_d3.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_UnfoldingComponentLinearIndependence
import Definitions.hex_25.hex_16.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CuspSpan
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_ff.hex_b5.Thm_GlobalTheory_CompHS_TorFlagEx_pushInvertible_of_hasTheta
import Theorems.hex_ff.hex_81.Thm_GlobalTheory_CompHS_TorFlagEx_torFlag_of_model
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_3e.hex_78.Thm_GlobalTheory_FlatAnyLevel_neatUnf_of_good
import Theorems.hex_9f.hex_b9.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_pos
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_84.hex_73.Thm_GlobalTheory_HSApp_vanBd_le_space
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_1d.hex_c3.Thm_GlobalTheory_SW_Emb_sub_mem
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e7.hex_9e.Thm_GlobalTheory_T_flagSpace_component_smooth_projective_connected
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_ThetaNormal_hasTheta_of_smooth
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_2c.hex_3d.Thm_UpperTheory_holomorphic_reduction_span
import Theorems.hex_a2.hex_79.Thm_UpperTheory_vanishing_sections_toroidal_flag_independent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open Filter Topology
open GlobalTheory GlobalTheory.CuspSpan
namespace GlobalTheory.CuspSpan
theorem _root_.solution (hP : Hypotheses2) {D : D7} {T : Core D} {j : ℕ} {Y : Deep T j} {e : ℕ} {o : ℝ}
    (hG : Y.Good e o) (hf : 2 < Module.finrank ℚ D.host.E / 2) (Z : Comp Y.d.Xo₂ Y.d.c₂)
    (la : GlobalTheory.AllWt.Weight (T.Q.Dw j)) {σ : Y.d.c₂.F →+* ℂ} (hσ : GoodEmb Y.d.c₂ σ) {m : ℕ} {ε : Fin m → ℂ}
    (hε : ∀ a : Fin m → Y.d.c₂.F, ∑ i, σ (a i) * ε i = 0 → a = 0) {g : Fin m → Rul Y.d.Xo₂ Y.d.c₂}
    (hg : ∀ i, g i ∈ secZ Y.d.Xo₂ Y.d.c₂ (exOf (T.Q.Dw j) la 0)) (hZ : ∀ i, g i ∈ suppOn Z)
    (hs : (∑ i, ε i • rdU (Y.U σ) (g i)) ∈ holSub (Y.U σ).X (modelWt (Y.U σ) (wtOf (T.Q.Dw j) la 0))) (i : Fin m) :
    g i ∈ cuspOn Y.U Z (wtOf (T.Q.Dw j) la 0) := by
  have h1 := (GlobalTheory.FlatAnyLevel.neatUnf_of_good D T j Y e o hG).pos
  obtain ⟨M, hsm, hb, hk⟩ := hP.p1 _ _ _ h1 _ Y.d.Xo₂ Y.d.c₂
  obtain ⟨TF⟩ := GlobalTheory.CompHS.TorFlagEx.torFlag_of_model M hsm hb hk
    (GlobalTheory.CompHS.TorFlagEx.pushInvertible_of_hasTheta M (GlobalTheory.ThetaNormal.hasTheta_of_smooth _ _ _ h1 _ _ _ M hsm))
  have ha := UpperTheory.holomorphic_reduction_span D T j Y e o hG Z TF la σ hσ m ε (fun i => ⟨g i, hg i⟩) hs
  obtain ⟨t, ht, hti⟩ := UpperTheory.vanishing_sections_toroidal_flag_independent _ _ _ _ _ _ TF Z la σ (GlobalTheory.T.flagSpace_component_smooth_projective_connected _ _ _ _ _ _ TF Z hG.geo) m ε hε _ ha i
  obtain ⟨f, hfs⟩ := GlobalTheory.HSApp.vanBd_le_space D T j Y e o hG hf Z TF la ht
  let g' : secZ Y.d.Xo₂ Y.d.c₂ (exOf (T.Q.Dw j) la 0) := ⟨g i, hg i⟩
  let f' : secZ Y.d.Xo₂ Y.d.c₂ (exOf (T.Q.Dw j) la 0) := ⟨f.1, GlobalTheory.CompHS.cusp_le_secZ Z Y.U la f.2⟩
  have h3 : GlobalTheory.CompHS.sec₀ TF.X Z _ f' = GlobalTheory.CompHS.sec₀ TF.X Z _ g' := hfs.trans hti
  have h4 : (g' - f').1 ∈ suppOn Z := sub_mem (hZ i) f.2.2
  have h0 : g' - f' = 0 := GlobalTheory.CompHS.eq_zero_of_sec₀ TF.X Z h4
    (((GlobalTheory.CompHS.sec₀ TF.X Z _).map_sub g' f').trans (sub_eq_zero.2 h3.symm))
  have h2 : g i = f.1 := congrArg Subtype.val (sub_eq_zero.1 h0)
  rw [h2]
  exact f.2
end GlobalTheory.CuspSpan
