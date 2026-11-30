-- Prove2me | solution 1 for Auto.aux_exp_pi_lt_81
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:38:18.072326+00:00
-- url     : https://prove2.me/submissions/7d159198-602b-4928-8383-cee9aa29bd49

import Mathlib

theorem solution : Real.exp Real.pi < 81 := by
  have h1 : Real.exp Real.pi < Real.exp 4 := Real.exp_lt_exp.mpr Real.pi_lt_four
  have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h4 : Real.exp 1 ^ 4 < 3 ^ 4 := by
    gcongr
  linarith [h4, show (3:ℝ) ^ 4 = 81 by norm_num]
