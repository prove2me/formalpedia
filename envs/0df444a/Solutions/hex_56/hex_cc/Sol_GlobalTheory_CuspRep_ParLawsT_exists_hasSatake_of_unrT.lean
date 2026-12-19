-- Prove2me | solution 1 for GlobalTheory.CuspRep.ParLawsT.exists_hasSatake_of_unrT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:54:35.692029+00:00
-- url     : https://prove2.me/submissions/b73a6f55-9ca9-4ec2-bf40-e525e5cc0ff5

import Mathlib
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalIffUnrOfLawsT
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTExistsIff
import Definitions.hex_05.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
import Theorems.hex_f8.hex_b4.Thm_GlobalTheory_CuspRep_ParLawsT_hasSatake_of_repEquiv
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_07.hex_e0.Thm_GlobalTheory_BZBridge_main
import Theorems.hex_8f.hex_18.Thm_GlobalTheory_CompanionTheory_BZNuPair_WhitCover_main
import Theorems.hex_fc.hex_01.Thm_GlobalTheory_CompanionTheory_CoinvExact_main
import Theorems.hex_aa.hex_ef.Thm_GlobalTheory_CompanionTheory_ContraSub_main
import Theorems.hex_cb.hex_4e.Thm_GlobalTheory_CompanionTheory_CuspJm_main
import Theorems.hex_b3.hex_41.Thm_GlobalTheory_CompanionTheory_LangSumSub_main
import Theorems.hex_61.hex_2b.Thm_GlobalTheory_CompanionTheory_MirPair_ShearLat_main
import Theorems.hex_fe.hex_fd.Thm_GlobalTheory_CompanionTheory_ProdFL_main
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_main
import Theorems.hex_e2.hex_6d.Thm_GlobalTheory_CosocleOfContra_main
import Theorems.hex_43.hex_79.Thm_GlobalTheory_CuspRep_ParLawsT_isRecT_locRecT
import Theorems.hex_57.hex_22.Thm_GlobalTheory_CuspSupportExist_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_4f.Thm_GlobalTheory_ExactIrr_main
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_GLq_HcRing_main
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_GLq_ResCuspProd_main
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_HCComm_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_80.hex_53.Thm_GlobalTheory_IrrQuot_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_af.hex_c8.Thm_GlobalTheory_LocCompSplit_main
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_bf.hex_1b.Thm_GlobalTheory_RecT_isSpherical_iff_unr_of_lawsT
import Theorems.hex_01.hex_0b.Thm_GlobalTheory_RecT_lawsT_iff
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_16.hex_26.Thm_GlobalTheory_SatakeExists_main
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_SimilarTranspose_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_a1.hex_f6.Thm_GlobalTheory_SqIntUnit_main
import Theorems.hex_25.hex_63.Thm_GlobalTheory_SymmetricSimilarTranspose_main
import Theorems.hex_b4.hex_94.Thm_GlobalTheory_ThetaLiftGL_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main
import Theorems.hex_69.hex_d1.Thm_GlobalTheory_bernsteinZelevinskyFiniteness_holds
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_26.hex_20.Thm_UpperTheory_Reformulated_B_DYha2_main
import Theorems.hex_b1.hex_a1.Thm_UpperTheory_Reformulated_B_DYhc8_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
import Theorems.hex_8f.hex_00.Thm_UpperTheory_Reformulated_B_Yoa6_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.CuspRep.ParLaws
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
namespace GlobalTheory.CuspRep.ParLawsT
theorem _root_.solution (hT : UpperTheory.Zero.LLC.RecTExists) (h : IsPlaceOver A w)
    {σ : IrrRep (GL (Fin a) (w.adicCompletion E))} (hu : (locRecT hT h (cls σ)).unr) : ∃ α, HasSatake σ.ρ α := by
  obtain ⟨b, hb, H⟩ := isRecT_locRecT hT h
  have hs := (GlobalTheory.RecT.isSpherical_iff_unr_of_lawsT E Ω A w h b hb _ ((GlobalTheory.RecT.lawsT_iff b hb _).2 H) (cls σ)).2 hu
  obtain ⟨α, hα⟩ := GlobalTheory.SatakeExists.main GlobalTheory.bernsteinZelevinskyFiniteness_holds (w.adicCompletion E) a
    ⟨(cls σ).2.rep.V, (cls σ).2.rep.ρ, (cls σ).2.rep.smooth, (cls σ).2.rep.irr⟩ hs
  exact ⟨α, hasSatake_of_repEquiv (equivRep σ).symm σ.irr hα⟩
end GlobalTheory.CuspRep.ParLawsT
