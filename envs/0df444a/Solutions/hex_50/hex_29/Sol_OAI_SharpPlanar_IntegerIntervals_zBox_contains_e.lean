-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerIntervals.zBox_contains_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-06T03:32:22.847068+00:00
-- url     : https://prove2.me/submissions/6d9e4aaf-4ba1-4765-9dcf-eb8277bd5833

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031
import Theorems.hex_17.hex_3f.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_e
import Theorems.hex_60.hex_0f.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_inv_e
import Theorems.hex_22.hex_cc.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_rat_e
import Theorems.hex_96.hex_ae.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_scale_e
import Theorems.hex_b7.hex_83.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_rat_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Intervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer interval arithmetic for a planar Fourier certificate

Real and complex interval operations with precision `10^30`, including checked
Taylor bounds for the complex exponential and rational Fourier kernels.
-/

namespace SharpPlanar.IntegerIntervals

lemma denBox_contains {a : RBox} {x : ℝ} (hx : a.Contains x) :
    (denBox a).Contains ((x:ℂ)+Complex.I*(2/5:ℂ)) := by
  constructor
  · simpa [denBox] using hx
  · simpa [denBox] using RBox.contains_rat_e 2 5 (by norm_num)
lemma zBox_contains_e_oai {a : RBox} {x : ℝ} (hx : a.Contains x)
    (hi : (denBox a).GoodInv) : (zBox a).Contains (pointZ x) := by
  have hc : (CBox.rat 0 1 (-2) 5).Contains (-Complex.I*(2/5:ℂ)) := by
    convert CBox.contains_rat_e 0 1 (-2) 5 (by norm_num) (by norm_num) using 1 <;> first | rfl | ring
  have hh := CBox.contains_add_e
    (CBox.contains_scale_e (CBox.contains_inv_e (denBox_contains hx) hi) (-4) 3 (by norm_num)) hc
  unfold zBox
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [pointZ,div_eq_mul_inv,sub_eq_add_neg]
  ring

end SharpPlanar.IntegerIntervals

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerIntervals.zBox_contains_e_oai := @OAI.SharpPlanar.IntegerIntervals.zBox_contains_e_oai
