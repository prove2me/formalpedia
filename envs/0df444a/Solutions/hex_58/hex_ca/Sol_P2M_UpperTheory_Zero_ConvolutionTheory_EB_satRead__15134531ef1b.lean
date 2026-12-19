-- Prove2me | solution 1 for P2M_UpperTheory_Zero_ConvolutionTheory_EB_satRead__15134531ef1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T02:08:08.679158+00:00
-- url     : https://prove2.me/submissions/696f76c5-cc96-4c24-bb3a-b428d9140b5f

import Definitions.hex_11.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_HeckeComponentVectors_HeckeFixedSplitPlace
import Definitions.hex_9a.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_HeckeComponentVectors_TjZeroAct
import Definitions.hex_8e.hex_73.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_HeckeComponentVectors_HeckeVecFst
import Definitions.hex_3b.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_HeckeComponentVectors_SatakeConjugateInverse
import Definitions.hex_f1.hex_f1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_Imports
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_ULie_Before_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ea.hex_85.Thm_UpperTheory_Zero_ConvolutionTheory_EB_hkAct
import Theorems.hex_a1.hex_54.Thm_UpperTheory_Zero_ConvolutionTheory_EB_sat2Ex
import Theorems.hex_9c.hex_8c.Thm_UpperTheory_Zero_ConvolutionTheory_EB_sat2Slice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open UpperTheory.Zero.ConvolutionTheory.EB PositivityTheory.Rg.BcB.F.RS
attribute [local instance] borelG borelF borelA borelH
namespace UpperTheory.Zero.ConvolutionTheory.EB
theorem _root_.solution :
    UpperTheory.Zero.ConvolutionTheory.EB.SatRead₁ := by
  intro E _ _ _ a b l₁ l₂ D A S Z L hS hZ f hf _ hL _ w hw hwZ t ht
  have h := hkAct E a b l₁ l₂ D A S Z L hS hZ f hL w hw hwZ
  obtain ⟨B₁, B₂, h1, h2, h3, h4⟩ := sat2Ex E a b w _ _ (pairRt a b w) f t hf (fun i => (h 0 i).1.1)
    fun p i => ((h p i).1.2).symm.trans (congrFun (ht p) i)
  refine ⟨B₁, B₂, h1, h2, h3, ?_, ?_⟩
  · rintro φ ⟨i, m, e⟩
    exact (sat2Slice E a b w _ _ _ (h4 i)).1 φ m e
  · rintro φ ⟨i, m, e⟩
    exact (sat2Slice E a b w _ _ _ (h4 i)).2 φ m e
end UpperTheory.Zero.ConvolutionTheory.EB
