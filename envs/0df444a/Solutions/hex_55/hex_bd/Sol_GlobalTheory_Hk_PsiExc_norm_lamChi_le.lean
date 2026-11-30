-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.norm_lamChi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:55.55319+00:00
-- url     : https://prove2.me/submissions/e8e21293-691b-4b56-855b-9acf6a617129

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
theorem _root_.solution (𝓕 : LFam) (χ : AddChar 𝓕.G ℂ) (n : ℕ) : ‖𝓕.lamChi χ n‖ ≤ 2 * Λ n := by
  refine le_trans ?_ (𝓕.lam_le n)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (𝓕.lam_nonneg g n)]
end GlobalTheory.Hk.PsiExc
