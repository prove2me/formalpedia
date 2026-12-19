-- Prove2me | solution 1 for GlobalTheory.UnipFDAdapted.exists_fd_mass_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:00:48.746903+00:00
-- url     : https://prove2.me/submissions/43d00463-4133-47f7-baef-4fc94cf2bf86

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainUnit
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoundedHeightReduction
import Definitions.hex_80.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBThird
import Definitions.hex_96.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainUnipotent
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_7e.hex_d4.Thm_GlobalTheory_AbelianSumIdentityFourth_main
import Theorems.hex_83.hex_c8.Thm_GlobalTheory_AdelicSvN_main
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_BoxSlice_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_7a.hex_5c.Thm_GlobalTheory_CompInjInt_main
import Theorems.hex_40.hex_ed.Thm_GlobalTheory_ConeSmallSerInt_isCompact_ht_le
import Theorems.hex_8c.hex_1b.Thm_GlobalTheory_ConjRelDbl_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6e.hex_13.Thm_GlobalTheory_DblCompare_main
import Theorems.hex_1a.hex_de.Thm_GlobalTheory_DblGoodInt_main
import Theorems.hex_a8.hex_60.Thm_GlobalTheory_DblInt_main
import Theorems.hex_a2.hex_80.Thm_GlobalTheory_DblSiegelChar_main
import Theorems.hex_63.hex_59.Thm_GlobalTheory_DblSiegelInv_main
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_DblSiegelNZ_main
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_DblSiegelX_main
import Theorems.hex_20.hex_ab.Thm_GlobalTheory_DblTransp_main
import Theorems.hex_37.hex_2d.Thm_GlobalTheory_DblUniq_main
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_DeterminantSimpLemma_main
import Theorems.hex_28.hex_33.Thm_GlobalTheory_DiagonalKeyIdentity_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_74.hex_82.Thm_GlobalTheory_DoublingEvLaw_main
import Theorems.hex_b0.hex_10.Thm_GlobalTheory_DoublingEvaluationL2_main
import Theorems.hex_cb.hex_fe.Thm_GlobalTheory_EvPoint_main
import Theorems.hex_9e.hex_68.Thm_GlobalTheory_EvZeroAdm_main
import Theorems.hex_85.hex_5e.Thm_GlobalTheory_EvZeroUniqDbl_main
import Theorems.hex_40.hex_85.Thm_GlobalTheory_EvZeroUniqFun_main
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_EvZeroUniqOfHyp_main
import Theorems.hex_d6.hex_78.Thm_GlobalTheory_EvZeroUniq_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_f4.hex_1e.Thm_GlobalTheory_FourSumComposition_main
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_FramedForms_main
import Theorems.hex_40.hex_f1.Thm_GlobalTheory_GaugeEx_IntBasis_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_3a.hex_33.Thm_GlobalTheory_HeisComb_main
import Theorems.hex_67.hex_1d.Thm_GlobalTheory_HermitianFormFacts_main
import Theorems.hex_60.hex_6a.Thm_GlobalTheory_InertIwasawaUnram_main
import Theorems.hex_dd.hex_c0.Thm_GlobalTheory_IntegerScalarIntegral_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_61.hex_f6.Thm_GlobalTheory_IsotropicVectorExistence_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_IterativeScalingBound_main
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_KeyLemmaTwo_main
import Theorems.hex_83.hex_28.Thm_GlobalTheory_LagrUniqW_main
import Theorems.hex_38.hex_02.Thm_GlobalTheory_LagrangianAverage_main
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_LatOpenCptAny_main
import Theorems.hex_b8.hex_5e.Thm_GlobalTheory_LatOpenCpt_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_ba.hex_71.Thm_GlobalTheory_LinFormBound_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_aa.hex_84.Thm_GlobalTheory_MixUniq_main
import Theorems.hex_a9.hex_7f.Thm_GlobalTheory_MixXDblUniq_main
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_MixXEvUniq_main
import Theorems.hex_4a.hex_dc.Thm_GlobalTheory_MixXUniq_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_a4.hex_c2.Thm_GlobalTheory_PositiveFormRecursion_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_1f.hex_32.Thm_GlobalTheory_RealAlgebraCharacters_main
import Theorems.hex_9c.hex_8e.Thm_GlobalTheory_SchrCharPure_main
import Theorems.hex_69.hex_27.Thm_GlobalTheory_SchrodingerUniq_main
import Theorems.hex_c4.hex_19.Thm_GlobalTheory_SchwartzTranslate_main
import Theorems.hex_d2.hex_57.Thm_GlobalTheory_SiegelAvgCore_main
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_de.hex_3b.Thm_GlobalTheory_SiegelLagr_main
import Theorems.hex_c0.hex_6d.Thm_GlobalTheory_SliceModelT_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_38.hex_fc.Thm_GlobalTheory_StdPar_isClosed_unip
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_bf.hex_3c.Thm_GlobalTheory_SvNLinear_main
import Theorems.hex_e8.hex_d9.Thm_GlobalTheory_SympGen_main
import Theorems.hex_42.hex_de.Thm_GlobalTheory_ThK_TorusCentre_main
import Theorems.hex_4a.hex_e5.Thm_GlobalTheory_ThetaChange_main
import Theorems.hex_fb.hex_c6.Thm_GlobalTheory_ThetaFunctionalUnique_main
import Theorems.hex_84.hex_df.Thm_GlobalTheory_ThetaInj_main
import Theorems.hex_c2.hex_84.Thm_GlobalTheory_ThetaTransformMeas_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_12.hex_99.Thm_GlobalTheory_UnipCT_isClosed_unip
import Theorems.hex_e4.hex_d7.Thm_GlobalTheory_UnipCompact_exists_bounded_translate
import Theorems.hex_5d.hex_a8.Thm_GlobalTheory_UnipFD_main
import Theorems.hex_d1.hex_b7.Thm_GlobalTheory_UnipUniq_main
import Theorems.hex_da.hex_51.Thm_GlobalTheory_UnitNormRealPartBound_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_VectorInclusion_main
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_WeilSchrodingerHerm_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
open GlobalTheory GlobalTheory.UnipFDAdapted
namespace GlobalTheory.UnipFDAdapted
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r s : ℕ),
    B.IsGood σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∃ (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')), μ.IsHaarMeasure ∧
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ ∧ μ 𝓕 = 1 := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' i₀ i₁ r s hB hW hH
  obtain ⟨R, hR⟩ := GlobalTheory.UnipCompact.exists_bounded_translate F E σ B _ _ W W₁ H' _ _ _ _ hB hW hH
  refine GlobalTheory.UnipFD.main F E σ W H' ⟨Subtype.val ⁻¹' {g : UA σ W.J | ht g ≤ R},
    (GlobalTheory.UnipCT.isClosed_unip σ W H').isClosedEmbedding_subtypeVal.isCompact_preimage
      (GlobalTheory.ConeSmallSerInt.isCompact_ht_le R), fun u => ?_⟩
  obtain ⟨γ, hγ, hle⟩ := hR u.1 u.2
  exact ⟨⟨γ, hγ.2⟩, Subgroup.mem_subgroupOf.2 hγ.1, hle⟩
end GlobalTheory.UnipFDAdapted
