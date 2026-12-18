-- Prove2me | solution 1 for GlobalTheory.OmegaHT.Bundle.bundle_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:42:06.312672+00:00
-- url     : https://prove2.me/submissions/ae8c1380-668f-4544-a8ea-2a0c146a440c

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_bf.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBundleOfLinkSpanGlue
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_OmegaHT_Bundle_linearIndependent_of_holdsP
import Theorems.hex_a6.hex_fc.Thm_GlobalTheory_OmegaHT_Bundle_natCast_ne_zero_of_flat
import Theorems.hex_23.hex_13.Thm_GlobalTheory_OmegaHT_Bundle_crd_app
import Theorems.hex_bc.hex_92.Thm_GlobalTheory_OmegaHT_Bundle_exists_center
import Theorems.hex_a9.hex_e4.Thm_GlobalTheory_OmegaHT_Bundle_not_le_chart
import Theorems.hex_e5.hex_24.Thm_GlobalTheory_OmegaHT_Bundle_exists_sections
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_97.hex_12.Thm_GlobalTheory_ChainPts_FrameNorm_norm_le_one_iff
import Theorems.hex_5b.hex_61.Thm_GlobalTheory_ChainPts_FrameNorm_norm_valF_le_one
import Theorems.hex_f6.hex_0b.Thm_GlobalTheory_ChainPts_FrameNorm_valF_eq_valHom
import Theorems.hex_c4.hex_0c.Thm_GlobalTheory_ChainPts_FrameNorm_valHom_resG
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_78.hex_59.Thm_GlobalTheory_OmegaHT_coef_true
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_f7.hex_ce.Thm_GlobalTheory_TupleGlue_exists_sections
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_11.Thm_GlobalTheory_ZH_GradedCharts_exists_sections
import Theorems.hex_d7.hex_4a.Thm_GlobalTheory_ZH_PowSec_exists_sections
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM resM_resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
open GlobalTheory.VB (IsFrame)
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Bundle
open GlobalTheory.ChainPts.FrameNorm (valHom valF_eq_valHom valHom_resG norm_valF_le_one norm_le_one_iff)
namespace GlobalTheory.OmegaHT.Bundle
theorem _root_.solution : GlobalTheory.OmegaHT.LinkSt → GlobalTheory.OmegaHT.SpanSt → GlobalTheory.OmegaHT.GlueSt → GlobalTheory.OmegaHT.BundleSt := by
  intro hL hS hG E _ _ _ H Dw Xo p W Y i₀ Z hp hW _ B hB h ho r x hx hb
  obtain ⟨F, s, k, hF, hd⟩ := hL E H Dw Xo p W Y i₀ Z B.X h r x hx
  choose V η hz hP hC using exists_sections Z h x k.frame hF hd hb
  haveI := B.isIntegral
  haveI := B.flat
  have hp0 := natCast_ne_zero_of_flat B.str hp.ne_zero
  let V' : B.X ⊕ Fin Z.m → B.X.Opens := fun α => Sum.rec V (fun a => h ⁻¹ᵁ (Z.U a).1) α
  let η' : ∀ α, Fin r → Γ(F, V' α) := fun α => Sum.rec (motive := fun α => Fin r → Γ(F, V' α)) η s α
  have hP' : ∀ α, SectionsSatisfyAtPrime p (η' α) := by
    rintro (z | a)
    · exact hP z
    · exact ⟨s a, k.frame a, fun i => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hC' : ∀ α, CutsSec Z h x true k.frame (η' α) := by
    rintro (z | a)
    · exact hC z
    · intro y w hw _ _ _ hV
      refine absurd ?_ (not_le_chart Z hp y a)
      rw [← hw]
      exact hV
  obtain ⟨G, ι, hGr, he⟩ := hG B.X F r (B.X ⊕ Fin Z.m) V' η' (fun z => ⟨Sum.inl z, hz z⟩)
    (fun α U hU => linearIndependent_of_holdsP hp0 (hP' α) U hU)
    (fun α β => hS E H Dw Xo p W Y i₀ Z hp hW B hB h ho r x true F s k.frame _ _ _ _ (hP' α) (hP' β) (hC' α) (hC' β))
  choose e hef heι using he
  have hs' : ∀ a : Fin Z.m, IsFrame (F := G) (U := h ⁻¹ᵁ (Z.U a).1) (e (Sum.inr a)) := fun a => hef (Sum.inr a)
  have tr : ∀ (a : Fin Z.m) (α) (l i : Fin r),
      GlobalTheory.ChainPts.coef true (hef α) (hs' a) l i = crd (k.frame a) (η' α l) i := fun a α l i => by
    rw [coef_true, crd_app ι (hs' a) (k.frame a) (heι (Sum.inr a)), heι]
  refine ⟨G, fun a => e (Sum.inr a), hGr, hs', ?_, ?_⟩
  · intro K _ w a a' φ φ' hφ hφ' j
    exact Eq.mpr (congrArg (fun c => IsCombAtG (Y Z.i).t _ _ c _)
      (funext fun i => congrArg (valF w _) (tr a' (Sum.inr a) i j))) (k.glue K w a a' φ φ' hφ hφ' j)
  · intro y w hw a φ hφ U f hf hU cf v hv
    obtain ⟨z, hc⟩ := exists_center (↥y.C.S) w
    have hV := hc _ (hz z)
    refine (hC z y w hw a φ hφ hV cf v hv).trans ?_
    refine Iff.trans ?_ (norm_le_one_iff true (hef (Sum.inl z)) hf (hs' a) (↥y.C.S) w hV hU cf)
    refine forall_congr' fun l => Iff.of_eq (congrArg (fun c => ‖c‖ ≤ 1) (Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg (fun c => cf i * valF _ _ c) (tr a (Sum.inl z) l i).symm
end GlobalTheory.OmegaHT.Bundle
