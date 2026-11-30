-- Prove2me | solution 1 for LiCriterion.XiGrowth.norm_f_modif_of_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:16.280778+00:00
-- url     : https://prove2.me/submissions/2acb4890-8bc2-47ae-8f45-75daace17c56

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_9e.hex_cb.Thm_LiCriterion_XiGrowth_f_modif_eq_of_one_lt

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ}
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    {x : ℝ} (hx : 1 < x) : ‖PR.f_modif x‖ ≤ C * rexp (-(p * x)) := by
  rw [f_modif_eq_of_one_lt hx]
  have : ‖((evenKernel 0 x : ℂ) - 1)‖ = |evenKernel 0 x - 1| := by
    rw [show ((evenKernel 0 x : ℂ) - 1) = ((evenKernel 0 x - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_real _
  rw [this]
  exact hker x hx.le
end LiCriterion.XiGrowth
