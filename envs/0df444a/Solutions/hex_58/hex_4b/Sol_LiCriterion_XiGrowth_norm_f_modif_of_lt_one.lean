-- Prove2me | solution 1 for LiCriterion.XiGrowth.norm_f_modif_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:30.602086+00:00
-- url     : https://prove2.me/submissions/22f744de-6a3e-4ea0-969f-45e9a398d48a

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_dc.hex_06.Thm_LiCriterion_XiGrowth_f_modif_eq_of_lt_one

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ}
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖PR.f_modif x‖ ≤ x ^ (-(1/2) : ℝ) * (C * rexp (-(p / x))) := by
  have hinv : 1 ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
  -- the functional equation, at `a = 0`
  have hFE : evenKernel 0 x = x ^ (-(1/2) : ℝ) * evenKernel 0 (1 / x) := by
    rw [evenKernel_functional_equation 0 x, evenKernel_eq_cosKernel_of_zero,
      Real.rpow_neg hx0.le]
    ring
  have hval : PR.f_modif x = ((x ^ (-(1/2) : ℝ) * (evenKernel 0 (1 / x) - 1) : ℝ) : ℂ) := by
    rw [f_modif_eq_of_lt_one hx0 hx1, hFE]
    push_cast
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  have hb := hker (1 / x) hinv
  have hpx : p * (1 / x) = p / x := by ring
  rw [hpx] at hb
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le _)
end LiCriterion.XiGrowth
