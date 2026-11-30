-- Prove2me | solution 1 for LiCriterion.XiGrowth.integrand_le_of_mem_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:08:02.641662+00:00
-- url     : https://prove2.me/submissions/d58311bc-eaca-4e15-9d71-bb11643fdb78

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_2e.hex_d3.Thm_LiCriterion_XiGrowth_rpow_mul_exp_neg_le
import Theorems.hex_84.hex_ad.Thm_LiCriterion_XiGrowth_norm_f_modif_of_one_lt
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    (w : ℂ) {x : ℝ} (hx : x ∈ Ioi (1:ℝ)) :
    ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ ≤
      C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) * rexp (-(p/2 * x)) := by
  have hx1 : (1:ℝ) < x := hx
  have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx1
  set B := max (w.re - 1) 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hnorm : ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ = x ^ (w.re - 1) * ‖PR.f_modif x‖ := by
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  rw [hnorm]
  have hfb := norm_f_modif_of_one_lt hker hx1
  have hstep : x ^ (w.re - 1) * ‖PR.f_modif x‖ ≤ x ^ (w.re - 1) * (C * rexp (-(p * x))) :=
    mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg hx0.le _)
  refine le_trans hstep ?_
  -- `x ^ (σ - 1) ≤ x ^ B` because `x ≥ 1`
  have hmono : x ^ (w.re - 1) ≤ x ^ B :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_left _ _)
  have hstep2 : x ^ (w.re - 1) * (C * rexp (-(p * x))) ≤ x ^ B * (C * rexp (-(p * x))) := by
    have : (0:ℝ) ≤ C * rexp (-(p * x)) := by positivity
    exact mul_le_mul_of_nonneg_right hmono this
  refine le_trans hstep2 ?_
  -- split the exponential and apply the elementary majorant at rate `p/2`
  have hsplit : rexp (-(p * x)) = rexp (-(p/2 * x)) * rexp (-(p/2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  have hkey := rpow_mul_exp_neg_le (u := x) (A := B) (p := p/2) hx0 hB0 (by positivity)
  calc x ^ B * (C * (rexp (-(p/2 * x)) * rexp (-(p/2 * x))))
      = C * (x ^ B * rexp (-(p/2 * x))) * rexp (-(p/2 * x)) := by ring
    _ ≤ C * rexp (B * Real.log (B / (p/2))) * rexp (-(p/2 * x)) := by
        have hxB : x ^ B * rexp (-(p/2 * x)) ≤ rexp (B * Real.log (B / (p/2))) := by
          have : -(p / 2 * x) = -(p/2 * x) := rfl
          exact hkey
        have hnn : (0:ℝ) ≤ rexp (-(p/2 * x)) := (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxB hC.le) hnn
end LiCriterion.XiGrowth
