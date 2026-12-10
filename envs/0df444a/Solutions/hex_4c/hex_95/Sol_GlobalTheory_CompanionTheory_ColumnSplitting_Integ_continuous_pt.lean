-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.Integ.continuous_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:35.500811+00:00
-- url     : https://prove2.me/submissions/b88360c0-a820-4604-9821-34a53c1026b7

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_54.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaar
import Definitions.hex_99.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralShiftHerm
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_46.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobiMapsExist
import Definitions.hex_bb.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableThetaKernelProduct
import Theorems.hex_13.hex_c2.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_Integ_continuous_jn
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_Integ_continuous_bl
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_8e.hex_4e.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_continuous_ww
import Theorems.hex_e3.hex_58.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_mx
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_6d.hex_05.Thm_GlobalTheory_DivDual_Dv_inv
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_36.hex_cc.Thm_GlobalTheory_LatNhds_continuous_mt
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_MixModel_continuous_mt
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_3f.hex_9f.Thm_GlobalTheory_RealWeil_continuous_mt
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c4.hex_5d.Thm_GlobalTheory_UnipMean_Sc_inv
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting
open GlobalTheory.CompanionTheory.ColumnSplitting.Integ
variable {D : D7} {n t : ℕ} {B W : HSp D}
namespace GlobalTheory.CompanionTheory.ColumnSplitting.Integ
theorem _root_.solution {d : HypDec B W t} (hn : W.rank + t = n) (I : IkD d n)
    (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E) :
    Continuous fun p : I.l.K × Par D n t W =>
      mm (mt B ((p.1 : GA D B)⁻¹)) (mm (XU d hn x₀ p.2.1 p.2.2.1) (bl hn 1 p.2.2.2 0 1)) := by
  have := isTopologicalRing_tens (F := D.host.F) (E := D.host.E) (R := AF D.host.F)
  obtain ⟨-, k2, -, -, k5, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  obtain ⟨-, g2, -, -, g5, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D W
  have hT := (top_mx (D := D) B.rank n).1
  have hU : Continuous fun p : I.l.K × Par D n t W => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hh : Continuous fun p : I.l.K × Par D n t W => p.2.1 := continuous_fst.comp continuous_snd
  have hy : Continuous fun p : I.l.K × Par D n t W => p.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hX : Continuous fun p : I.l.K × Par D n t W => XU d hn x₀ p.2.1 p.2.2.1 :=
    (continuous_const.matrix_mul hU).add (continuous_const.matrix_mul
      ((continuous_jn hn).comp (((continuous_ww x₀).comp hh).prodMk continuous_const)))
  exact ((continuous_mt B).comp (continuous_subtype_val.comp continuous_fst).inv).matrix_mul
    (hX.matrix_mul ((continuous_bl hn).comp hy))
end GlobalTheory.CompanionTheory.ColumnSplitting.Integ
