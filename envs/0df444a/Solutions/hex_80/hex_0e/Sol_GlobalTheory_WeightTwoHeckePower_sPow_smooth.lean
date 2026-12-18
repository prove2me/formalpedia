-- Prove2me | solution 1 for GlobalTheory.WeightTwoHeckePower.sPow_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T08:51:51.532068+00:00
-- url     : https://prove2.me/submissions/3226af23-8fe5-480d-94cd-3c2554048043

import Mathlib
import Definitions.hex_a8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckePowOne
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericModelComplexSmooth
import Definitions.hex_cd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothOfRelativeDimensionFibrePower
import Definitions.hex_00.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SPowSmooth
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_2b.hex_fc.Thm_GlobalTheory_AmpleBig_IsLocalFn_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ArInt_Model_IsConst_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_FibPow_smoothOfRelativeDimension_pow
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_HermLB_Isometric_pow
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ff.hex_5a.Thm_GlobalTheory_KeyFam_Val_pow
import Theorems.hex_62.hex_0b.Thm_GlobalTheory_KeyRoot_IsVal_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_SimilUnit_IsVal_pow
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_f9.hex_7f.Thm_GlobalTheory_UPel_HT_Gen_CxSmooth_genModel_smooth
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_4d.hex_1e.Thm_GlobalTheory_Weight_StrictPos_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_02.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Mult_pow
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.WeightTwoHeckePower
open GlobalTheory GlobalTheory.WeightTwoHeckePower
namespace GlobalTheory.WeightTwoHeckePower
theorem _root_.solution : ∀ (G : GDatum) (gb : GBase G ℂ) (N : ℕ), 3 ≤ N → ∀ (X : GenModel gb N) (r : ℕ),
    ∃ d : ℕ, SmoothOfRelativeDimension d (sPow X r) := by
  intro G gb N hN X r
  obtain ⟨⟨d, hd⟩, hA⟩ := GlobalTheory.UPel.HT.Gen.CxSmooth.genModel_smooth G gb N hN X
  have h := GlobalTheory.FibPow.smoothOfRelativeDimension_pow X.univ.A _ hA r
  exact ⟨_, (inferInstance : SmoothOfRelativeDimension (r * (G.m * G.n * Module.finrank ℚ G.F / 2) + d)
    ((GlobalTheory.KS.pow X.univ.A r).hom ≫ X.s))⟩
end GlobalTheory.WeightTwoHeckePower
