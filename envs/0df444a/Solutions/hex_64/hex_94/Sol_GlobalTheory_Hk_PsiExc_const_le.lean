-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.const_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:40:18.753262+00:00
-- url     : https://prove2.me/submissions/61181746-3888-498f-affd-efe184d6fa5a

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
theorem _root_.solution {c₀ C l W : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C) (hl1 : 1 ≤ l) (hl : l ≤ 3 * W)
    (hW1 : 1 ≤ W) : C * l ^ 2 + 2 / (c₀ / (8 * l)) ≤ (9 * C + 48 / c₀) * W ^ 4 := by
  have h1 : l ^ 2 ≤ (3 * W) ^ 2 := by gcongr
  have h2 : W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
  have h3 : W ≤ W ^ 4 := le_self_pow₀ hW1 (by norm_num)
  have h4 : 2 / (c₀ / (8 * l)) = 48 / c₀ * (l / 3) := by field_simp; norm_num
  have h5 : 48 / c₀ * (l / 3) ≤ 48 / c₀ * W ^ 4 := by gcongr; linarith
  have h6 : C * l ^ 2 ≤ C * (9 * W ^ 4) := by gcongr; linarith
  rw [h4]
  linarith
end GlobalTheory.Hk.PsiExc
