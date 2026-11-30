-- Prove2me | solution 1 for LiCriterion.XiGrowth.norm_mellin_le_bnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:21.508851+00:00
-- url     : https://prove2.me/submissions/02e63ea3-43fd-4ea5-ab07-b9a4e28662f7

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_ae.hex_cc.Thm_LiCriterion_XiGrowth_norm_mellin_f_modif_le
import Theorems.hex_fd.hex_bc.Thm_LiCriterion_XiGrowth_term_le

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (w : ℂ) :
    ‖mellin PR.f_modif w‖ ≤ bnd C p ‖w‖ := by
  refine le_trans (norm_mellin_f_modif_le hC hp hker w) ?_
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hre1 : w.re ≤ ‖w‖ := le_trans (le_abs_self _) hre
  have hre2 : -‖w‖ ≤ w.re := neg_le_of_abs_le hre
  have hA : max (3/2 - w.re) 0 ≤ 3/2 + ‖w‖ := by
    apply max_le <;> [linarith; positivity]
  have hB : max (w.re - 1) 0 ≤ ‖w‖ := by
    apply max_le <;> [linarith; positivity]
  have h1 := term_le (le_max_right (3/2 - w.re) 0) hA hp
  have h2 := term_le (le_max_right (w.re - 1) 0) hB (by positivity : (0:ℝ) < p/2)
  unfold bnd
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hC.le) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hC.le) (by positivity)
end LiCriterion.XiGrowth
