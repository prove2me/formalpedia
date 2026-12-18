-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_stMain_of_b48601593898
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:03:10.986484+00:00
-- url     : https://prove2.me/submissions/7eee0800-81f8-47cd-ac68-701174488dbd

import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Definitions.hex_fd.hex_29.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_LeDimQuotientHorizontal
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_14.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PCharacterised
import Definitions.hex_9a.hex_d0.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsClosedOfCoheight
import Theorems.hex_e2.hex_13.Thm_P2M_ChowFormHeightComparison__CF_M_charZero_iff_7772bb88c91b
import Theorems.hex_9e.hex_4e.Thm_P2M_ChowFormHeightComparison__CF_M_core_c71c203c43de
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_14.hex_28.Thm_Formalism_L2_Col_GSD_Iso_dim_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_2b.hex_6e.Thm_GlobalTheory_FlagZ_charZero
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsChowForm IsMultiHomog relComps localMult chowDegree reduceMod
  HermNorm ArchData fsLog cycleIntegral fundCycle chowHt divCycle vertTerm specFirst)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
namespace ChowFormHeightComparison₂.CF
theorem _root_.solution (hV : StVert) (hA : StArch) (hR : GroundTheory.Heights₂.Heights.ChowHeightRecursion.Statement)
    (hS : GroundTheory.Heights₂.Heights.ChowFormSection.Statement) (hMul : GroundTheory.Heights₂.Heights.ChowHeightMul.Statement)
    (hPt : GroundTheory.Heights₂.Heights.ProjPrimeHasPoint.Statement) : StMain := by
  rintro K _ _ m H e Z _ p L s hX hE hF δ f hf hδ a ⟨h, hh, rfl⟩
  exact M.core hV hA hR hS hMul hPt hX hE hF hh e Z (𝟙 Z) ((M.charZero_iff hE).1 hX.charZero) hX.dim_eq δ f hf hδ
end ChowFormHeightComparison₂.CF
