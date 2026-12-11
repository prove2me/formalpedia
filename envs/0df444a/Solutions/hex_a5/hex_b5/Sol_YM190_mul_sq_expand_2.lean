-- Prove2me | solution 2 for YM190.mul_sq_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:53:40.409455+00:00
-- url     : https://prove2.me/submissions/052a6e14-36b5-4e32-b5b7-f023a1a2157a

import Theorems.hex_84.hex_25.Thm_YM190_add_assoc_c
import Theorems.hex_fe.hex_41.Thm_YM190_add_mul_c
import Theorems.hex_bb.hex_35.Thm_YM190_mul_add_c
import Theorems.hex_5f.hex_6a.Thm_YM190_mul_assoc_c
import Theorems.hex_71.hex_b7.Thm_YM190_mul_comm_c
import Theorems.hex_13.hex_ec.Thm_YM190_succ_mul_c
import Theorems.hex_9c.hex_07.Thm_YM190_zero_add_c
import Theorems.hex_fa.hex_98.Thm_YM190_zero_mul_c

open YM190

theorem solution (a b x y : Nat) :
    (a * x + b * y) * (a * x + b * y) =
      (a * a) * (x * x) + (2 * a * b) * (x * y) + (b * b) * (y * y) := by
  have h1 : (a * x) * (a * x) = (a * a) * (x * x) := by
    rw [mul_assoc_c, ← mul_assoc_c x a x, mul_comm_c x a, mul_assoc_c a x x, ← mul_assoc_c]
  have h2 : (a * x) * (b * y) = (a * b) * (x * y) := by
    rw [mul_assoc_c, ← mul_assoc_c x b y, mul_comm_c x b, mul_assoc_c b x y, ← mul_assoc_c]
  have h3 : (b * y) * (a * x) = (a * b) * (x * y) := by
    rw [mul_comm_c (b * y) (a * x), h2]
  have h4 : (b * y) * (b * y) = (b * b) * (y * y) := by
    rw [mul_assoc_c, ← mul_assoc_c y b y, mul_comm_c y b, mul_assoc_c b y y, ← mul_assoc_c]
  have h2ab : (a * b) * (x * y) + (a * b) * (x * y) = (2 * a * b) * (x * y) := by
    have h2m : a * b + a * b = 2 * a * b := by
      rw [mul_assoc_c 2 a b, succ_mul_c, succ_mul_c, zero_mul_c, zero_add_c]
    rw [← add_mul_c, h2m]
  calc (a * x + b * y) * (a * x + b * y)
      = (a * x) * (a * x) + (a * x) * (b * y) + ((b * y) * (a * x) + (b * y) * (b * y)) := by
          rw [add_mul_c, mul_add_c, mul_add_c]
    _ = (a * a) * (x * x) + (a * b) * (x * y) + ((a * b) * (x * y) + (b * b) * (y * y)) := by
          rw [h1, h2, h3, h4]
    _ = ((a * a) * (x * x) + ((a * b) * (x * y) + (a * b) * (x * y))) + (b * b) * (y * y) := by
          rw [add_assoc_c ((a * a) * (x * x)), ← add_assoc_c ((a * b) * (x * y)), ← add_assoc_c ((a * a) * (x * x))]
    _ = (a * a) * (x * x) + (2 * a * b) * (x * y) + (b * b) * (y * y) := by
          rw [h2ab]
