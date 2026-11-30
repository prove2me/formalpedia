-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.norm_term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:55:00.381949+00:00
-- url     : https://prove2.me/submissions/1af49efe-6f31-4f26-8832-03d1a4920dee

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
theorem _root_.solution {u β σ : ℝ} (hu : 1 ≤ u) (h1 : 1 / 2 ≤ β) (h2 : β ≤ σ) :
    ‖(u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤ 2 * u ^ σ := by
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  have := Real.rpow_le_rpow_of_exponent_le hu h2
  calc _ ≤ u ^ σ / (1 / 2) := by gcongr
    _ = _ := by ring
end GlobalTheory.Hk.PsiExc
