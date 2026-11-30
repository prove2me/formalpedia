-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.total_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:48:54.278873+00:00
-- url     : https://prove2.me/submissions/947e142f-17cc-44fd-b934-06ad726d463a

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Hk_PsiExc_pow_four_mul_exp_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {δ P K M Y u T W : ℝ} (hδ0 : 0 < δ) (hP : 0 < P) (hK0 : 0 < K) (hM0 : 0 ≤ M)
    (hu0 : 0 < u) (hW1 : 1 ≤ W) (hW2 : W ^ 2 = Real.log u) (hT : T = Real.exp (δ * W))
    (hT2 : 2 ≤ T) (hTu : T ≤ u) (hM : M ≤ K * W ^ 4) (hpow : Y ≤ u / T / T) :
    P * (u * Real.log u ^ 2 / T + Real.log u) + (18 * (M * u / T) + 4 * (T * M * Y) + 2 * Y) ≤
      (14 + (2 * P + 22 * K + 2) * (24 * (2 / δ) ^ 4)) * u * Real.exp (-(δ / 2) * W) := by
  have hW0 : 0 ≤ W := by linarith
  have hE := Real.exp_pos (-(δ / 2) * W)
  have hT0 : 0 < T := by linarith
  have hR1 : 1 ≤ u / T := (one_le_div hT0).2 hTu
  have hW4 : 1 ≤ W ^ 4 := one_le_pow₀ hW1
  have t1 : M * u / T ≤ K * (W ^ 4 * (u / T)) := by
    rw [mul_div_assoc, ← mul_assoc]; gcongr
  have t2 : T * M * Y ≤ K * (W ^ 4 * (u / T)) := by
    calc T * M * Y ≤ T * (K * W ^ 4) * (u / T / T) := by
          rcases le_total 0 Y with hY | hY
          · gcongr
          · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hY).trans (by positivity)
      _ = _ := by field_simp
  have t3 : Y ≤ W ^ 4 * (u / T) := by
    refine hpow.trans ((div_le_self (by positivity) (by linarith)).trans ?_)
    nlinarith
  have t4 : u * Real.log u ^ 2 / T + Real.log u ≤ 2 * (W ^ 4 * (u / T)) := by
    have h2 : W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
    have e : u * Real.log u ^ 2 / T = W ^ 4 * (u / T) := by rw [← hW2]; ring
    rw [e, ← hW2]
    nlinarith
  have t5 : W ^ 4 * (u / T) ≤ 24 * (2 / δ) ^ 4 * (u * Real.exp (-(δ / 2) * W)) := by
    have := mul_le_mul_of_nonneg_left (pow_four_mul_exp_le hδ0 hW0) hu0.le
    rw [Real.exp_neg, ← hT] at this
    calc _ = u * (W ^ 4 * T⁻¹) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have t6 := mul_le_mul_of_nonneg_left t4 hP.le
  have t7 := mul_le_mul_of_nonneg_left t5 (by positivity : 0 ≤ 2 * P + 22 * K + 2)
  have t8 := mul_pos hu0 hE
  generalize W ^ 4 * (u / T) = R at *
  calc _ ≤ (2 * P + 22 * K + 2) * R := by linarith
    _ ≤ _ := by linarith
end GlobalTheory.Hk.PsiExc
