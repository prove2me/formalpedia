-- Prove2me | solution 1 for BrauerEPRMatching.expand_sq_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:55:24.843481+00:00
-- url     : https://prove2.me/submissions/e8265330-369c-4e06-9f27-9397a16a522b

import Theorems.hex_65.hex_b4.Thm_BrauerEPRMatching_mul_reassoc4

open BrauerEPRMatching

theorem solution (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y)
      = (a * a) * (x * x) - (2 * (a * b)) * (x * y) + (b * b) * (y * y) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [mul_reassoc4 a x a x, mul_reassoc4 a x b y, mul_reassoc4 b y a x, mul_reassoc4 b y b y]
  rw [Int.mul_comm b a, Int.mul_comm y x]
  have h2 : (2 * (a * b)) * (x * y) = (a * b) * (x * y) + (a * b) * (x * y) := by
    rw [Int.mul_assoc 2 (a * b) (x * y)]
    omega
  omega
