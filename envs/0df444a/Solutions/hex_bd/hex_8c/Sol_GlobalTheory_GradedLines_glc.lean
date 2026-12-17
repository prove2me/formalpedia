-- Prove2me | solution 1 for GlobalTheory.GradedLines.glc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:37.656944+00:00
-- url     : https://prove2.me/submissions/a41f9427-d399-40f0-beeb-5517ac3294fd

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatementStatement
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneSkewConjStatement
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanishStatement
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormulaStatement
import Definitions.hex_ed.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormulaStatement
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvatureStatement
import Definitions.hex_2d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagWeightGramCurvatureStatement
import Definitions.hex_d0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVanishOnFiberTangentStatement
import Definitions.hex_b6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExistsStatement
import Definitions.hex_cc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSumStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositiveStatement
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvatureStatement
import Definitions.hex_4c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHolds
import Theorems.hex_74.hex_50.Thm_GlobalTheory_GradedLines_vertForm_nonneg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2f.hex_71.Thm_GlobalTheory_T_flag_chart_weight_curvature
import Theorems.hex_5c.hex_26.Thm_GlobalTheory_T_flag_weight_gram_curvature
import Theorems.hex_05.hex_42.Thm_GlobalTheory_T_lineChern_weightNormSq_eq_vertForm_add_horizForm
import Theorems.hex_38.hex_46.Thm_GlobalTheory_T_line_gram_curvature_formula
import Theorems.hex_b5.hex_19.Thm_GlobalTheory_T_theta_zero_one_lower_vanish
import Theorems.hex_1d.hex_f8.Thm_GlobalTheory_T_theta_zero_one_skew_conj
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLines
namespace GlobalTheory.GradedLines
theorem _root_.solution : GradedLineCurvature := by
  intro E _ _ _ _ _ ι _ n U H Y π A e hH hA he y hy
  refine ⟨GlobalTheory.T.theta_zero_one_skew_conj E ι n U H Y π A e hH hA he y hy, GlobalTheory.T.theta_zero_one_lower_vanish E ι n U H Y π A e hH hA he y hy,
    GlobalTheory.T.line_gram_curvature_formula E ι n U H Y π A e hH hA he y hy, fun lam => ⟨GlobalTheory.T.lineChern_weightNormSq_eq_vertForm_add_horizForm E ι n U H Y π A e hH hA he y hy
      (GlobalTheory.T.line_gram_curvature_formula E ι n U H Y π A e hH hA he y hy) lam, fun h => vertForm_nonneg H π e h y,
      GlobalTheory.T.flag_chart_weight_curvature E ι n U H Y π A e hH hA he y hy lam, GlobalTheory.T.flag_weight_gram_curvature E ι n U H Y π A e hH hA he y hy lam⟩⟩
end GlobalTheory.GradedLines
