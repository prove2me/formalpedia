-- Prove2me | solution 2 for YM190.add_triples
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:54:18.652171+00:00
-- url     : https://prove2.me/submissions/be421a92-8109-4973-8283-3a0ef117b135

import Theorems.hex_84.hex_25.Thm_YM190_add_assoc_c
import Theorems.hex_c4.hex_62.Thm_YM190_add_comm_c
import Theorems.hex_fe.hex_41.Thm_YM190_add_mul_c

open YM190

theorem solution (a1 b1 c1 a2 b2 c2 x y z : Nat) :
    (a1 * x + b1 * y + c1 * z) + (a2 * x + b2 * y + c2 * z) =
      (a1 + a2) * x + (b1 + b2) * y + (c1 + c2) * z := by
  rw [add_mul_c, add_mul_c, add_mul_c]
  have hmid : (a1 * x + b1 * y) + (a2 * x + b2 * y) = (a1 * x + a2 * x) + (b1 * y + b2 * y) := by
    rw [add_assoc_c (a1 * x), ← add_assoc_c (b1 * y), add_comm_c (b1 * y) (a2 * x),
        add_assoc_c (a2 * x), ← add_assoc_c (a1 * x)]
  calc (a1 * x + b1 * y + c1 * z) + (a2 * x + b2 * y + c2 * z)
      = (a1 * x + b1 * y) + ((c1 * z + (a2 * x + b2 * y)) + c2 * z) := by
          rw [add_assoc_c (a1 * x + b1 * y), ← add_assoc_c (c1 * z)]
    _ = (a1 * x + b1 * y) + (((a2 * x + b2 * y) + c1 * z) + c2 * z) := by
          rw [add_comm_c (c1 * z) (a2 * x + b2 * y)]
    _ = ((a1 * x + b1 * y) + (a2 * x + b2 * y)) + (c1 * z + c2 * z) := by
          rw [add_assoc_c (a2 * x + b2 * y), ← add_assoc_c (a1 * x + b1 * y)]
    _ = ((a1 * x + a2 * x) + (b1 * y + b2 * y)) + (c1 * z + c2 * z) := by
          rw [hmid]
