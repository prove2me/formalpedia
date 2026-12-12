-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_le_a14_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:46:42.27257+00:00
-- url     : https://prove2.me/submissions/277bf4da-d0b3-4e49-a660-c5f272bb1fd5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
import Theorems.hex_9f.hex_3d.Thm_Helfgott_psi_b23_gap

open Finset
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 0

theorem exp_23_le : Real.exp 23 ≤ 10 ^ 10 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 23 = Real.exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 1 ^ 23 ≤ (2.7182818286 : ℝ) ^ 23 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h.le 23
    _ ≤ 10 ^ 10 := by norm_num

theorem sum_Icc_eq_psi (y : ℝ) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) = Chebyshev.psi y := by
  rw [Chebyshev.psi]
  congr 1

theorem sqrt_ge {x c : ℝ} (hc : 0 ≤ c) (h : c ^ 2 ≤ x) : c ≤ √x := by
  calc c = √(c ^ 2) := (Real.sqrt_sq hc).symm
    _ ≤ √x := Real.sqrt_le_sqrt h

theorem psi_le_10004 {y : ℝ} (hy : 4e6 ≤ y) : Chebyshev.psi y ≤ 1.0004 * y := by
  rcases le_or_gt y (10 ^ 10) with h | h
  · have hc := (abs_le.1 (Helfgott.psi_cert_gap y (by linarith) h)).2
    have hs : 2000 ≤ √y := sqrt_ge (by norm_num) (by norm_num; linarith)
    have hss : √y * √y = y := Real.mul_self_sqrt (by linarith)
    nlinarith
  · have hb := (abs_lt.1 (Helfgott.psi_b23_gap y (exp_23_le.trans h.le))).2
    linarith

theorem solution (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y := by
  rw [sum_Icc_eq_psi]
  exact psi_le_10004 (by linarith)
