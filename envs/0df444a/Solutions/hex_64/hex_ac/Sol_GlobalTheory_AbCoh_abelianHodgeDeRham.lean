-- Prove2me | solution 1 for GlobalTheory.AbCoh.abelianHodgeDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:51:31.044785+00:00
-- url     : https://prove2.me/submissions/1be7b991-5e91-4647-9a9e-93b8ebf6ad33

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeOneFormFrameAndSquareStatement
import Definitions.hex_fd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamGlobalFormsBaseChangeStatement
import Definitions.hex_2d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsClosedStatement
import Definitions.hex_4c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupSelfZeroDeRhamAbelianStatement
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToStructureH1SurjectiveStatement
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfFormInjectiveOfH0Const
import Definitions.hex_b9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperH2ExteriorSquareIsoStatement
import Definitions.hex_7b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianStructureCohomologyStatementStatement
import Definitions.hex_a9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsProjectiveRankStatement
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamH1RankPrimitiveStatement
import Definitions.hex_cc.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamLocallyFreeHodgeDegenerates
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_AbCoh_ofForm_injective_of_H0Const
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_7f.hex_6f.Thm_GlobalTheory_CechDR_isPull1_pullHH1
import Theorems.hex_a5.hex_43.Thm_GlobalTheory_CechDR_isPullForm_pullForm
import Theorems.hex_ce.hex_a4.Thm_GlobalTheory_CechDR_isPullO_pullHO1
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_T_abelianScheme_globalOneForms_closed
import Theorems.hex_e9.hex_4e.Thm_GlobalTheory_T_abelianScheme_global_oneForms_projective_rank
import Theorems.hex_82.hex_50.Thm_GlobalTheory_T_abelianScheme_oneFormFrame_and_square
import Theorems.hex_c5.hex_e5.Thm_GlobalTheory_T_abelian_structure_cohomology_statement
import Theorems.hex_31.hex_dd.Thm_GlobalTheory_T_cup_self_zero_de_rham_abelian
import Theorems.hex_4a.hex_d5.Thm_GlobalTheory_T_de_rham_global_forms_base_change
import Theorems.hex_b2.hex_ea.Thm_GlobalTheory_T_de_rham_h1_rank_primitive
import Theorems.hex_3c.hex_61.Thm_GlobalTheory_T_de_rham_to_structure_h1_surjective
import Theorems.hex_23.hex_81.Thm_GlobalTheory_T_hyper_h2_exterior_square_iso
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh
namespace GlobalTheory.AbCoh
theorem _root_.solution : GlobalTheory.Published.AbelianHodgeDeRham := by
  intro R _ A _ g hA hg
  obtain ⟨hfr, h0, -, -⟩ := GlobalTheory.T.abelianScheme_oneFormFrame_and_square R A g hA hg
  obtain ⟨hO, hW, hB1, -⟩ := GlobalTheory.T.abelian_structure_cohomology_statement R A g hA hg
  have hcl := GlobalTheory.T.abelianScheme_globalOneForms_closed R A g hA hg
  have hs := GlobalTheory.T.de_rham_to_structure_h1_surjective R A g hA hg
  have hH := (GlobalTheory.T.de_rham_h1_rank_primitive R A g hA hg).1
  refine ⟨⟨hH.1, hH.2.1, fun p ↦ (hH.2.2 p).trans (by push_cast; rfl)⟩,
    GlobalTheory.T.hyper_h2_exterior_square_iso R _ (OAff A.hom) hfr h0 hcl hs hW (GlobalTheory.T.cup_self_zero_de_rham_abelian R A g hA hg),
    GlobalTheory.T.abelianScheme_global_oneForms_projective_rank R A g hA hg, hO, ⟨hcl, ofForm_injective_of_H0Const R _ (OAff A.hom) h0, hs⟩, ?_⟩
  intro R' _ _ X' s' φ h
  obtain ⟨⟨e₁, he₁⟩, e₂, he₂⟩ := GlobalTheory.T.de_rham_global_forms_base_change R A g hA hg R' X' s' φ h
  obtain ⟨e₃, he₃⟩ := hB1 R' X' s' φ h
  refine ⟨⟨e₁, fun c ↦ ?_⟩, ⟨e₂, fun c ↦ ?_⟩, e₃, fun c ↦ ?_⟩
  · rw [he₁]; exact isPull1_pullHH1 h.w c
  · rw [he₂]; exact isPullForm_pullForm h.w c
  · rw [he₃]; exact isPullO_pullHO1 h.w c
end GlobalTheory.AbCoh
