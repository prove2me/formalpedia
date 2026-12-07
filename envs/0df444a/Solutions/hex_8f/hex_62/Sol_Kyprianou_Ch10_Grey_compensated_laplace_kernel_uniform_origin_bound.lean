-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compensated_laplace_kernel_uniform_origin_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:50:23.052128+00:00
-- url     : https://prove2.me/submissions/d5471fb5-2b54-43b9-8b25-642c0aedc7a9

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (q x : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hx : 0 < x) :
    |(Real.exp (-(q*x)) - 1 + q * (1-Real.exp (-x))) / (1-Real.exp (-x))^2| ≤
      8 + 2/(1-Real.exp (-1))^2 := by
  let e := 1 - Real.exp (-x)
  have he : 0 < e := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hqE : Real.exp (-(q*x)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hq.le hx.le))
  have hD : 0 < 1 - Real.exp (-1 : ℝ) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [abs_div, abs_of_nonneg (sq_nonneg (1 - Real.exp (-x)))]
  change |Real.exp (-(q*x)) - 1 + q*e| / e^2 ≤ _
  by_cases hx1 : x ≤ 1
  · have h15 : 0 < 1+x := by linarith
    have hExp : Real.exp (-x) ≤ 1/(1+x) := by
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) h15).mpr (by simpa only [add_comm] using Real.add_one_le_exp x)
    have heb : x/2 ≤ e := by
      have hh : x/2 ≤ x/(1+x) := div_le_div_of_nonneg_left hx.le h15 (by linarith)
      have hh' : x/(1+x) = 1 - 1/(1+x) := by field_simp; ring
      rw [hh'] at hh
      exact hh.trans (sub_le_sub_left hExp 1)
    have hqx : |-(q*x)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hq.le hx.le)]
      exact (mul_le_of_le_one_left hx.le hq1).trans hx1
    have hxx : |-x| ≤ 1 := by simpa [abs_of_pos hx] using hx1
    have h1 := Real.norm_exp_sub_one_sub_id_le hqx
    have h2 := Real.norm_exp_sub_one_sub_id_le hxx
    simp only [Real.norm_eq_abs, sub_neg_eq_add, abs_neg, abs_of_pos hx, abs_of_pos (mul_pos hq hx)] at h1 h2
    have hN : |Real.exp (-(q*x)) - 1 + q*e| ≤ 2*x^2 := by
      rw [show Real.exp (-(q*x)) - 1 + q*e =
        (Real.exp (-(q*x)) - 1 + q*x) - q*(Real.exp (-x)-1+x) by dsimp [e]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hq]
      have hqx2 : (q*x)^2 ≤ x^2 :=
        pow_le_pow_left₀ (mul_nonneg hq.le hx.le) (mul_le_of_le_one_left hx.le hq1) 2
      have hq2 := mul_le_of_le_one_left (sq_nonneg x) hq1
      linarith [h1.trans hqx2, mul_le_mul_of_nonneg_left h2 hq.le]
    have hde : (x/2)^2 ≤ e^2 := pow_le_pow_left₀ (by positivity) heb 2
    have hd8 : |Real.exp (-(q*x)) - 1 + q*e| / e^2 ≤ 8 := by
      apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
      linarith
    exact hd8.trans (le_add_of_nonneg_right (by positivity))
  · have hxe : 1 - Real.exp (-1 : ℝ) ≤ e := by
      dsimp [e]
      exact sub_le_sub_left (Real.exp_monotone (by linarith)) 1
    have hA : |Real.exp (-(q*x)) - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hqE)]
      linarith [Real.exp_pos (-(q*x))]
    have hE : |q*e| ≤ 1 := by
      rw [abs_of_pos (mul_pos hq he)]
      refine (mul_le_of_le_one_left he.le hq1).trans ?_
      dsimp [e]
      linarith [Real.exp_pos (-x)]
    have hN : |Real.exp (-(q*x)) - 1 + q*e| ≤ 2 :=
      (abs_add_le ..).trans (by linarith)
    refine ((div_le_div_of_nonneg_right hN (sq_nonneg e)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hD)
        (pow_le_pow_left₀ hD.le hxe 2))).trans ?_
    exact le_add_of_nonneg_left (by norm_num)
