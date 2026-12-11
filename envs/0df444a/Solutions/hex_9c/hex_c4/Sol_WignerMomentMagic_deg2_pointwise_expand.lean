-- Prove2me | solution 1 for WignerMomentMagic.deg2_pointwise_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:54:24.695591+00:00
-- url     : https://prove2.me/submissions/a5d38530-812f-4eb4-bc42-f721a4204880

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (v0 v1 v2 x : Int) :
    x * ((v0 + x * (v1 + x * v2)) * (v0 + x * (v1 + x * v2))) =
      v0 * v0 * x +
      2 * v0 * v1 * (x * x) +
      (v1 * v1 + 2 * v0 * v2) * (x * (x * x)) +
      2 * v1 * v2 * (x * (x * (x * x))) +
      v2 * v2 * (x * (x * (x * (x * x)))) := by
  have hlin : v0 + x * (v1 + x * v2) = (v0 + v1 * x) + v2 * (x * x) := by
    rw [Int.mul_add, Int.mul_comm x v1, ← Int.mul_assoc x x v2, Int.mul_comm (x * x) v2, Int.add_assoc]
  rw [hlin]
  have hsq : ∀ A B C : Int, ((A + B) + C) * ((A + B) + C) =
      A * A + 2 * (A * B) + B * B + 2 * (A * C) + 2 * (B * C) + C * C := by
    intro A B C
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_comm B A, Int.mul_comm C A, Int.mul_comm C B]
    omega
  rw [hsq v0 (v1 * x) (v2 * (x * x)),
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have t1 : x * (v0 * v0) = v0 * v0 * x := Int.mul_comm _ _
  have t2 : x * (2 * (v0 * (v1 * x))) = 2 * v0 * v1 * (x * x) := by
    rw [← Int.mul_assoc v0 v1 x, Int.mul_comm x (2 * (v0 * v1 * x)),
        ← Int.mul_assoc 2 (v0 * v1) x, Int.mul_assoc (2 * (v0 * v1)) x x, ← Int.mul_assoc 2 v0 v1]
  have t3 : x * (v1 * x * (v1 * x)) = v1 * v1 * (x * (x * x)) := by
    rw [Int.mul_assoc v1 x (v1 * x), Int.mul_left_comm x v1 x, ← Int.mul_assoc v1 v1 (x * x),
        Int.mul_comm x (v1 * v1 * (x * x)), Int.mul_assoc (v1 * v1) (x * x) x, Int.mul_comm (x * x) x]
  have t4 : x * (2 * (v0 * (v2 * (x * x)))) = 2 * v0 * v2 * (x * (x * x)) := by
    rw [← Int.mul_assoc v0 v2 (x * x), Int.mul_comm x (2 * (v0 * v2 * (x * x))),
        ← Int.mul_assoc 2 (v0 * v2) (x * x), Int.mul_assoc (2 * (v0 * v2)) (x * x) x,
        Int.mul_comm (x * x) x, ← Int.mul_assoc 2 v0 v2]
  have t5 : x * (2 * (v1 * x * (v2 * (x * x)))) = 2 * v1 * v2 * (x * (x * (x * x))) := by
    rw [Int.mul_assoc v1 x (v2 * (x * x)), Int.mul_left_comm x v2 (x * x),
        ← Int.mul_assoc v1 v2 (x * (x * x)), Int.mul_comm x (2 * (v1 * v2 * (x * (x * x)))),
        ← Int.mul_assoc 2 (v1 * v2) (x * (x * x)), Int.mul_assoc (2 * (v1 * v2)) (x * (x * x)) x,
        Int.mul_comm (x * (x * x)) x, ← Int.mul_assoc 2 v1 v2]
  have t6 : x * (v2 * (x * x) * (v2 * (x * x))) = v2 * v2 * (x * (x * (x * (x * x)))) := by
    rw [Int.mul_assoc v2 (x * x) (v2 * (x * x)), Int.mul_left_comm (x * x) v2 (x * x),
        ← Int.mul_assoc v2 v2 ((x * x) * (x * x)), Int.mul_comm x (v2 * v2 * ((x * x) * (x * x))),
        Int.mul_assoc (v2 * v2) ((x * x) * (x * x)) x,
        Int.mul_assoc x x (x * x), Int.mul_comm (x * (x * (x * x))) x]
  rw [t1, t2, t3, t4, t5, t6, Int.add_mul]
  omega
