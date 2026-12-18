-- Prove2me | solution 1 for GlobalTheory.CuspSmoothLift.liftsCuspidalSmoothAt_of_liftsCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:06:47.873477+00:00
-- url     : https://prove2.me/submissions/4a6f43f3-c067-4e04-b334-503b580d5503

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelFirstStatement
import Definitions.hex_68.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelSecondStatement
import Definitions.hex_f9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelThirdStatement
import Definitions.hex_e2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelFourthStatement
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HorizontalThetaLevelFirstStatement
import Definitions.hex_2a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HorizontalThetaLevelSecondStatement
import Definitions.hex_d9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HorizontalThetaLevelThirdStatement
import Definitions.hex_b6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HorizontalThetaLevelFourthStatement
import Definitions.hex_45.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaFirstStatement
import Definitions.hex_89.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaSecondStatement
import Definitions.hex_73.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaThirdStatement
import Definitions.hex_e2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaFourthStatement
import Definitions.hex_71.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaFifthStatement
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaSixthStatement
import Definitions.hex_1f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaSeventhStatement
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeParabolicThetaEighthStatement
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VerticalThetaLevelFirstStatement
import Definitions.hex_f5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VerticalThetaLevelSecondStatement
import Definitions.hex_f4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VerticalThetaLevelThirdStatement
import Definitions.hex_ba.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VerticalThetaLevelFourthStatement
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalLiftsSmoothEverywhere
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_44.hex_94.Thm_GlobalTheory_T_horizontal_theta_level_first
import Theorems.hex_47.hex_f1.Thm_GlobalTheory_T_horizontal_theta_level_fourth
import Theorems.hex_6e.hex_ef.Thm_GlobalTheory_T_horizontal_theta_level_second
import Theorems.hex_54.hex_25.Thm_GlobalTheory_T_isAutFunSm_thetaLift_of_isCuspOfType
import Theorems.hex_25.hex_16.Thm_GlobalTheory_T_isCuspFun_theta_integral_of_integrableOn
import Theorems.hex_51.hex_7e.Thm_GlobalTheory_T_negative_parabolic_theta_eighth
import Theorems.hex_92.hex_e5.Thm_GlobalTheory_T_negative_parabolic_theta_fifth
import Theorems.hex_63.hex_20.Thm_GlobalTheory_T_negative_parabolic_theta_first
import Theorems.hex_a2.hex_e5.Thm_GlobalTheory_T_negative_parabolic_theta_fourth
import Theorems.hex_d5.hex_9c.Thm_GlobalTheory_T_negative_parabolic_theta_seventh
import Theorems.hex_13.hex_b7.Thm_GlobalTheory_T_negative_parabolic_theta_sixth
import Theorems.hex_8a.hex_d4.Thm_GlobalTheory_T_negative_parabolic_theta_third
import Theorems.hex_a8.hex_ba.Thm_GlobalTheory_T_negative_theta_level_first
import Theorems.hex_45.hex_b7.Thm_GlobalTheory_T_negative_theta_level_fourth
import Theorems.hex_59.hex_88.Thm_GlobalTheory_T_negative_theta_level_second
import Theorems.hex_4e.hex_df.Thm_GlobalTheory_T_negative_theta_level_third
import Theorems.hex_ce.hex_96.Thm_GlobalTheory_T_vertical_theta_level_first
import Theorems.hex_e8.hex_b8.Thm_GlobalTheory_T_vertical_theta_level_fourth
import Theorems.hex_db.hex_c6.Thm_GlobalTheory_T_vertical_theta_level_second
import Theorems.hex_8a.hex_bf.Thm_GlobalTheory_T_vertical_theta_level_third
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.CuspSmoothLift
namespace GlobalTheory.CuspSmoothLift
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → GlobalTheory.FunPr.Hypotheses₂ → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidalSmoothAt D := by
  intro hL hP D hS G₀ _ _ Pl0 T A Ks _ _ _ R G hR hG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t i j hi hj Φ hΦ φ hφ
    have hc := GlobalTheory.T.negative_theta_level_first hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ
    exact ⟨hc, GlobalTheory.T.negative_theta_level_second hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ hc, GlobalTheory.T.negative_theta_level_third hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ hc, GlobalTheory.T.negative_theta_level_fourth hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ hc⟩
  · intro t i j hi hj Φ hΦ φ hφ
    have hc := GlobalTheory.T.horizontal_theta_level_first hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ
    exact ⟨hc, GlobalTheory.T.horizontal_theta_level_second hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ hc, GlobalTheory.T.isCuspFun_theta_integral_of_integrableOn hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ hc, GlobalTheory.T.horizontal_theta_level_fourth hL hP D hS G₀ Pl0 T A Ks R G hR hG t i j hi hj Φ hΦ φ hφ hc⟩
  · intro i hi Φ hΦ φ hφ
    have hc := GlobalTheory.T.negative_parabolic_theta_first hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ
    exact ⟨hc, GlobalTheory.T.isAutFunSm_thetaLift_of_isCuspOfType hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ hc, GlobalTheory.T.negative_parabolic_theta_third hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ hc, GlobalTheory.T.negative_parabolic_theta_fourth hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ hc⟩
  · intro i hi Φ hΦ φ hφ
    have hc := GlobalTheory.T.negative_parabolic_theta_fifth hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ
    exact ⟨hc, GlobalTheory.T.negative_parabolic_theta_sixth hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ hc, GlobalTheory.T.negative_parabolic_theta_seventh hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ hc, GlobalTheory.T.negative_parabolic_theta_eighth hL hP D hS G₀ Pl0 T A Ks R G hR hG i hi Φ hΦ φ hφ hc⟩
  · intro t j hj Φ hΦ φ hφ
    have hc := GlobalTheory.T.vertical_theta_level_first hL hP D hS G₀ Pl0 T A Ks R G hR hG t j hj Φ hΦ φ hφ
    exact ⟨hc, GlobalTheory.T.vertical_theta_level_second hL hP D hS G₀ Pl0 T A Ks R G hR hG t j hj Φ hΦ φ hφ hc, GlobalTheory.T.vertical_theta_level_third hL hP D hS G₀ Pl0 T A Ks R G hR hG t j hj Φ hΦ φ hφ hc, GlobalTheory.T.vertical_theta_level_fourth hL hP D hS G₀ Pl0 T A Ks R G hR hG t j hj Φ hΦ φ hφ hc⟩
end GlobalTheory.CuspSmoothLift
