-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.ell_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:40:21.698605+00:00
-- url     : https://prove2.me/submissions/45f323a2-a6d2-45ba-9770-6a7918ece1f9

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.PsiExc
namespace GlobalTheory.Hk.PsiExc
theorem _root_.solution (𝓕 : LFam) {t T : ℝ} (h : |t| ≤ T) : 𝓕.ell t ≤ 𝓕.ell T := by
  have := 𝓕.B_ge
  refine Real.log_le_log (by positivity) ?_
  have h2 : |t| + 2 ≤ |T| + 2 := by linarith [le_abs_self T]
  exact mul_le_mul_of_nonneg_left h2 (by linarith)
end GlobalTheory.Hk.PsiExc
