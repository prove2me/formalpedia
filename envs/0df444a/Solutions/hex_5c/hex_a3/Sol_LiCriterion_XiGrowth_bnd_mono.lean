-- Prove2me | solution 1 for LiCriterion.XiGrowth.bnd_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:58.328439+00:00
-- url     : https://prove2.me/submissions/c6de33cf-3cc6-4aad-a838-38895c18dca5

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_e5.hex_54.Thm_LiCriterion_XiGrowth_maxlog_mono

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ} (hC : 0 < C) (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    bnd C p a ≤ bnd C p b := by
  have hq : (0:ℝ) < p/2 := by positivity
  have h1 : (3/2 + a) * max (Real.log ((3/2 + a) / p)) 0
      ≤ (3/2 + b) * max (Real.log ((3/2 + b) / p)) 0 := by
    refine mul_le_mul (by linarith) (maxlog_mono hp (by linarith) (by linarith))
      (le_max_right _ _) (by linarith)
  have h2 : a * max (Real.log (a / (p/2))) 0 ≤ b * max (Real.log (b / (p/2))) 0 :=
    mul_le_mul hab (maxlog_mono hq ha hab) (le_max_right _ _) (le_trans ha hab)
  unfold bnd
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hC.le) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hC.le) (by positivity)
end LiCriterion.XiGrowth
