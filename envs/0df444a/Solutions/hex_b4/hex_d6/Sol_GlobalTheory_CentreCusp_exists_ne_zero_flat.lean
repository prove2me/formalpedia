-- Prove2me | solution 1 for GlobalTheory.CentreCusp.exists_ne_zero_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:03:51.117498+00:00
-- url     : https://prove2.me/submissions/07dd8769-dc04-407f-aad2-c2f148ff4688

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_70.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqOfGenericUniqueComplexPoint
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspCentre
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_2c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsComponentFiniteDimensionalAndSpanned
import Definitions.hex_a7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormPairQuotientHorizontalGeneratorStatement
import Definitions.hex_62.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfContinuousReadingStatement
import Definitions.hex_47.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnReadingIntegerExponentSectionStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_79.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteType
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwSecOfConst
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentEqZero
import Definitions.hex_59.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalGeneratorZpowMulCuspFormMemSpan
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndicatorMemSSAndDomSpan
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsOfPrincipalLevelFieldOfDefinition
import Definitions.hex_20.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCoverComponentExtendsToRankOneCuspData
import Definitions.hex_c2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalCongruenceBackTriangularFrame
import Definitions.hex_cb.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealPlaceEmbeddings
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_92.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPositivityPrincipalisation
import Theorems.hex_32.hex_85.Thm_GlobalTheory_CentreCusp_flatSec_always
import Theorems.hex_e9.hex_64.Thm_GlobalTheory_CentreCusp_mul_ne_zero_of_inv
import Theorems.hex_c5.hex_bb.Thm_GlobalTheory_CentreCusp_exists_ne_zero_key
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_AllWt_even_wtOf
import Theorems.hex_d8.hex_ae.Thm_GlobalTheory_AllWt_homN_mul
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_AllWt_mul_mem_suppOn
import Theorems.hex_c4.hex_2e.Thm_GlobalTheory_AllWt_wtOf_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_40.hex_20.Thm_GlobalTheory_ArcLie_Cv_inv
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_39.hex_68.Thm_GlobalTheory_BddCusp_mul_mem_cuspOn_of_bdd
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_9f.hex_b9.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_pos
import Theorems.hex_82.hex_39.Thm_GlobalTheory_FlatLine_idem_mem_suppOn
import Theorems.hex_97.hex_30.Thm_GlobalTheory_FlatTwisting_wtOf_parWt_anti
import Theorems.hex_30.hex_ed.Thm_GlobalTheory_FlatTwisting_wtOf_parWt_neg
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_KeyUnitModels_IsMul_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_91.hex_4a.Thm_GlobalTheory_PlaceIdem_sig_mem
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open GlobalTheory GlobalTheory.CentreCusp
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine
  GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
namespace GlobalTheory.CentreCusp
theorem _root_.solution (hL : Laws U x) (Z : Comp Xo c) (τ : Psi H) (G : WTZ E) (hG : Even G.2)
    (h : ∃ f ∈ cuspOn U Z G, f ≠ 0) :
    (∃ f ∈ cuspOn U Z (G + wtOf Dw (flatWt Dw τ) 0), f ≠ 0) ∧ ∃ f ∈ cuspOn U Z (G + wtOf Dw (-flatWt Dw τ) 0), f ≠ 0 := by
  classical
  obtain ⟨f, hf, hf0⟩ := h
  obtain ⟨s⟩ := flatSec_always E H Dw l Xo c r U x hL Z τ
  have hK := (exists_ne_zero_key hL).1
  have hn : ∀ σ, GoodEmb c σ → ∀ z ∈ framesOn (U σ) Z, homN (U σ) x (wtOf Dw (flatWt Dw τ) 0) s.sig z = s.cInf σ :=
    fun σ hσ => by
      have e : goodOf c σ = σ := if_pos hσ
      have h := (image_eq_singleton_iff.1 (s.norm_inf σ)).2
      rw [e] at h
      exact h
  have hneg : wtOf Dw (-flatWt Dw τ) 0 = -wtOf Dw (flatWt Dw τ) 0 := GlobalTheory.FlatTwisting.wtOf_parWt_neg _
  refine ⟨⟨f * s.sig, ?_, mul_ne_zero_of_inv hf hf0 s.mul_inv⟩,
    ⟨f * s.inv, ?_, mul_ne_zero_of_inv hf hf0 ((mul_comm _ _).trans s.mul_inv)⟩⟩
  · refine GlobalTheory.BddCusp.mul_mem_cuspOn_of_bdd E H Dw l Xo c r U x Z _ s.sig hK hL.unf hL.pos (even_wtOf _ _)
      (GlobalTheory.FlatTwisting.wtOf_parWt_anti _) s.sig_mem ?_ (fun σ hσ => ⟨s.cInf σ, fun z hz => (hn σ hσ z hz).le⟩) G hG f hf
    rw [← s.idem_sig, mul_comm]; exact mul_mem_suppOn _ (idem_mem_suppOn Z)
  · refine GlobalTheory.BddCusp.mul_mem_cuspOn_of_bdd E H Dw l Xo c r U x Z (wtOf Dw (-flatWt Dw τ) 0) s.inv hK hL.unf hL.pos (even_wtOf _ _)
      (GlobalTheory.FlatTwisting.wtOf_parWt_anti (-fun τ' => if τ' = τ then -1 else 0)) ?_ ?_
      (fun σ hσ => ⟨(s.cInf σ)⁻¹, fun z hz => ?_⟩) G hG f hf
    · rw [hneg, GlobalTheory.FlatTw.exZ_neg_eq]; exact s.inv_mem
    · rw [← s.idem_inv, mul_comm]; exact mul_mem_suppOn _ (idem_mem_suppOn Z)
    · have h1 := homN_mul (U σ) x (even_wtOf (Dw := Dw) (flatWt Dw τ) 0) (even_wtOf (Dw := Dw) (-flatWt Dw τ) 0)
        s.sig s.inv z hz.1
      have hp := s.cInf_pos σ
      have ht := tested_of_homN_ne (U σ) x hz.1 ((hn σ hσ z hz).trans_ne hp.ne')
      rw [s.mul_inv, hn σ hσ z hz, ← wtOf_add', add_neg_cancel, wtOf_zero, homN_idem (U σ) x hz.1 hz.2 ht] at h1
      exact (eq_inv_of_mul_eq_one_right h1.symm).le
end GlobalTheory.CentreCusp
