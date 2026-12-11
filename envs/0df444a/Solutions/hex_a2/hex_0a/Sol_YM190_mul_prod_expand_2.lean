-- Prove2me | solution 2 for YM190.mul_prod_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:54:02.074302+00:00
-- url     : https://prove2.me/submissions/bffe59b5-1b73-4c03-80f6-984fc913a97a

import Theorems.hex_84.hex_25.Thm_YM190_add_assoc_c
import Theorems.hex_fe.hex_41.Thm_YM190_add_mul_c
import Theorems.hex_bb.hex_35.Thm_YM190_mul_add_c
import Theorems.hex_5f.hex_6a.Thm_YM190_mul_assoc_c
import Theorems.hex_71.hex_b7.Thm_YM190_mul_comm_c

open YM190

theorem solution (a b c d x y : Nat) :
    (a * x + b * y) * (c * x + d * y) =
      (a * c) * (x * x) + (a * d + b * c) * (x * y) + (b * d) * (y * y) := by
  have h1 : (a * x) * (c * x) = (a * c) * (x * x) := by
    rw [mul_assoc_c, ← mul_assoc_c x c x, mul_comm_c x c, mul_assoc_c c x x, ← mul_assoc_c]
  have h2 : (a * x) * (d * y) = (a * d) * (x * y) := by
    rw [mul_assoc_c, ← mul_assoc_c x d y, mul_comm_c x d, mul_assoc_c d x y, ← mul_assoc_c]
  have h3 : (b * y) * (c * x) = (b * c) * (x * y) := by
    rw [mul_assoc_c, ← mul_assoc_c y c x, mul_comm_c y c, mul_assoc_c c y x, mul_comm_c y x, ← mul_assoc_c]
  have h4 : (b * y) * (d * y) = (b * d) * (y * y) := by
    rw [mul_assoc_c, ← mul_assoc_c y d y, mul_comm_c y d, mul_assoc_c d y y, ← mul_assoc_c]
  calc (a * x + b * y) * (c * x + d * y)
      = (a * x) * (c * x) + (a * x) * (d * y) + ((b * y) * (c * x) + (b * y) * (d * y)) := by
          rw [add_mul_c, mul_add_c, mul_add_c]
    _ = (a * c) * (x * x) + (a * d) * (x * y) + ((b * c) * (x * y) + (b * d) * (y * y)) := by
          rw [h1, h2, h3, h4]
    _ = ((a * c) * (x * x) + ((a * d) * (x * y) + (b * c) * (x * y))) + (b * d) * (y * y) := by
          rw [add_assoc_c ((a * c) * (x * x)), ← add_assoc_c ((a * d) * (x * y)), ← add_assoc_c ((a * c) * (x * x))]
    _ = (a * c) * (x * x) + (a * d + b * c) * (x * y) + (b * d) * (y * y) := by
          rw [← add_mul_c]
