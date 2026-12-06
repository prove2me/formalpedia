-- Prove2me | solution 2 for GlobalTheory.RunJoin.log_le_of_le_two_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:45.64682+00:00
-- url     : https://prove2.me/submissions/9865121b-811d-463c-ba77-820c1557fdab

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageTwoLeLAndSigns
import Definitions.hex_5c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageRowsOfLe
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightsBelow
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeExpOfLogLe
import Definitions.hex_ea.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogLeOfLePowMulPow
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBounds
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledFamily
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupBoundsLeGeneratorConstantMulSize
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogTwoMulCountLeMulSize
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GamAtOfLawsCore
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SizePageRowsOfSizePageAt
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LowerBoundAtFramesFamilyWithScaledThetaRulesStatement
import Definitions.hex_1d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortThetaFamilyWithBlockPolynomialRulesStatement
import Definitions.hex_47.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledThetaLatticeGeneratorsNoCommonZeroStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicGermValueChartIndependentStatement
import Definitions.hex_ae.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGenerators
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory.RunIn GlobalTheory.BlockTh
open GlobalTheory GlobalTheory.RunJoin
namespace GlobalTheory.RunJoin
theorem _root_.solution {N a b d m : ℕ} (hN0 : 0 < N) (hN : N ≤ 2 * (a ^ m * (d * b ^ m))) :
    Real.log N ≤ Real.log 2 + (m : ℝ) * (Real.log a + Real.log b) + Real.log d := by
  have hR : (N : ℝ) ≤ 2 * ((a : ℝ) ^ m * ((d : ℝ) * (b : ℝ) ^ m)) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hA : (a : ℝ) ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hR
    linarith
  have hD : (d : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero, mul_zero] at hR
    linarith
  have hB : (b : ℝ) ^ m ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero, mul_zero] at hR
    linarith
  calc Real.log N ≤ Real.log (2 * ((a : ℝ) ^ m * ((d : ℝ) * (b : ℝ) ^ m))) := Real.log_le_log hNpos hR
    _ = Real.log 2 + ((m : ℝ) * Real.log a + (Real.log d + (m : ℝ) * Real.log b)) := by
      rw [Real.log_mul two_ne_zero (mul_ne_zero hA (mul_ne_zero hD hB)), Real.log_mul hA (mul_ne_zero hD hB),
        Real.log_mul hD hB, Real.log_pow, Real.log_pow]
    _ = Real.log 2 + (m : ℝ) * (Real.log a + Real.log b) + Real.log d := by ring
end GlobalTheory.RunJoin
