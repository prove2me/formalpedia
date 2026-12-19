-- Prove2me | solution 1 for GlobalTheory.RecT.isSpherical_iff_unr_of_lawsT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:53:03.087557+00:00
-- url     : https://prove2.me/submissions/748127aa-4b36-44b0-9a17-0636d01dab2b

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_8e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalSatakeEqLanglandsQuotientUnramified
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWeilDeligneEqDiagonalInv
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportOfPrincipalSeriesSubquotient
import Definitions.hex_d1.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRecTOfIsRec
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_cd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsExhaustionGLHolds
import Definitions.hex_77.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsMultisegmentsOutright
import Definitions.hex_89.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StandardCosocleGLHolds
import Definitions.hex_b0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentRepresentation
import Definitions.hex_4d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrothendieckRingPolynomialOutright
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_34.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaOfFiltration
import Definitions.hex_cc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaFiltrationHolds
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalIffUnrOfLawsT
import Theorems.hex_0d.hex_ed.Thm_GlobalTheory_RecT_SphLaw_sat
import Theorems.hex_4a.hex_68.Thm_CompanionTheory_RgGu_SRC_StageC_Emb_trans
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
import Theorems.hex_f6.hex_9a.Thm_GlobalTheory_CuspRep_ParLaws_exists_hasSatake
import Theorems.hex_57.hex_22.Thm_GlobalTheory_CuspSupportExist_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_4f.Thm_GlobalTheory_ExactIrr_main
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_GLq_HcRing_main
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_GLq_ResCuspProd_main
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_HCComm_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_80.hex_53.Thm_GlobalTheory_IrrQuot_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_af.hex_c8.Thm_GlobalTheory_LocCompSplit_main
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_LocLanglands_fixed_ne_bot_of_equiv
import Theorems.hex_08.hex_c6.Thm_GlobalTheory_LocLanglands_hasSupport_of_isSubquotient_prinSeries
import Theorems.hex_6f.hex_d9.Thm_GlobalTheory_LocLanglands_unr_eq_diag_inv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_b6.Thm_GlobalTheory_RecT_Model_good_of_toral
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_16.hex_26.Thm_GlobalTheory_SatakeExists_main
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_SimilarTranspose_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_SmGL_isUnram_unrChar
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_a1.hex_f6.Thm_GlobalTheory_SqIntUnit_main
import Theorems.hex_25.hex_63.Thm_GlobalTheory_SymmetricSimilarTranspose_main
import Theorems.hex_b4.hex_94.Thm_GlobalTheory_ThetaLiftGL_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main
import Theorems.hex_aa.hex_fa.Thm_GlobalTheory_WeilDeligne_WDRep_unr_diag
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_Whittaker_IsGeneric_of_surjective
import Theorems.hex_69.hex_d1.Thm_GlobalTheory_bernsteinZelevinskyFiniteness_holds
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk



set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.RecT
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RecT
namespace GlobalTheory.RecT
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a) (rc : IrrGL (w.adicCompletion E) → WD h), LawsT a ha rc → ∀ x : IrrGL (w.adicCompletion E), IsSpherical x.rep ↔ (rc x).unr := by
  intro E Ω _ _ _ _ _ A w h a ha rc H x
  haveI : CharZero (w.adicCompletion E) := charZero_of_injective_algebraMap (algebraMap E _).injective
  constructor
  · intro hs
    obtain ⟨α, hα⟩ := GlobalTheory.SatakeExists.main GlobalTheory.bernsteinZelevinskyFiniteness_holds (w.adicCompletion E) x.1
      ⟨x.2.rep.V, x.2.rep.ρ, x.2.rep.smooth, x.2.rep.irr⟩ hs
    rw [SphLaw.sat H x α hα]
    exact (WD.unr_mk _).2 (WDRep.unr_diag _)
  · intro hu
    obtain ⟨α, hα⟩ := GlobalTheory.LocLanglands.unr_eq_diag_inv E Ω A w h (rc x) hu
    obtain ⟨π, hπ⟩ := GlobalTheory.CuspRep.ParLaws.exists_hasSatake (k := w.adicCompletion E) α
    have φ := equivRep π
    have hπ' : HasSatake (cls π).rep α := ⟨IrrRep.irr _, fixed_ne_bot_of_equiv φ hπ.2.1,
      (IsSubquotient.of_surjective φ.toIntertwiningMap φ.toLinearEquiv.surjective).trans hπ.2.2⟩
    have e1 := SphLaw.sat H (cls π) α hπ'
    have hsupp := GlobalTheory.LocLanglands.hasSupport_of_isSubquotient_prinSeries (w.adicCompletion E) _
      (fun i => unrChar (w.adicCompletion E) (α i)) (fun i => isSmoothChar_of_isUnram (isUnram_unrChar _ _))
      (cls π).2.rep hπ'.2.2
    have hg : Good (cls π) := Model.good_of_toral ⟨_, hsupp, fun y hy => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
      rfl⟩
    have e2 : x = cls π := H.inj x (cls π) hg (hα.trans e1.symm)
    rw [e2]
    exact hπ'.2.1
end GlobalTheory.RecT
