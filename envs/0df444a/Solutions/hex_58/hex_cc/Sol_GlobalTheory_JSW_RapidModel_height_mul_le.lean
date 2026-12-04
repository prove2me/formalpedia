-- Prove2me | solution 1 for GlobalTheory.JSW.RapidModel.height_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:40.598483+00:00
-- url     : https://prove2.me/submissions/72b5cce7-3646-4540-b338-4f6c9e7424b9

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Theorems.hex_ad.hex_54.Thm_GlobalTheory_JSW_RapidModel_norm_toL_mul
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.RapidModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.JSW.RapidModel
theorem _root_.solution (x y : GL (Fin a) (Cinf E)) : height (x * y) ≤ (1 + 2 * a) * (height x * height y) := by
  have h1 := norm_toL_mul x.val y.val
  have h2 := norm_toL_mul (y⁻¹).val (x⁻¹).val
  have hx := one_le_height x
  have hy := one_le_height y
  have a1 : ‖toL x.val‖ ≤ height x := by unfold height; linarith [norm_nonneg (toL (x⁻¹).val)]
  have a2 : ‖toL (x⁻¹).val‖ ≤ height x := by unfold height; linarith [norm_nonneg (toL x.val)]
  have b1 : ‖toL y.val‖ ≤ height y := by unfold height; linarith [norm_nonneg (toL (y⁻¹).val)]
  have b2 : ‖toL (y⁻¹).val‖ ≤ height y := by unfold height; linarith [norm_nonneg (toL y.val)]
  have c1 : ‖toL x.val‖ * ‖toL y.val‖ ≤ height x * height y := mul_le_mul a1 b1 (norm_nonneg _) (by linarith)
  have c2 : ‖toL (y⁻¹).val‖ * ‖toL (x⁻¹).val‖ ≤ height x * height y := by
    rw [mul_comm]; exact mul_le_mul a2 b2 (norm_nonneg _) (by linarith)
  have c0 : 1 ≤ height x * height y := one_le_mul_of_one_le_of_one_le hx hy
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have e : height (x * y) = 1 + ‖toL (x.val * y.val)‖ + ‖toL ((y⁻¹).val * (x⁻¹).val)‖ := by
    unfold height; rw [mul_inv_rev]; rfl
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left c1 ha, mul_le_mul_of_nonneg_left c2 ha]
end GlobalTheory.JSW.RapidModel
