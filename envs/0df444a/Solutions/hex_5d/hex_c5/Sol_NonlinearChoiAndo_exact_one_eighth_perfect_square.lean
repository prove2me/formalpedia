-- Prove2me | solution 1 for NonlinearChoiAndo.exact_one_eighth_perfect_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:20:41.540854+00:00
-- url     : https://prove2.me/submissions/4cf38ed8-8634-457f-9b90-6558dfcb73ee

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

namespace NonlinearChoiAndo

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

end NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (a b : Int) :
    (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) = (3 * a - b) * (3 * a - b) ∧
    0 ≤ (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) := by
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  have h2 : (3 * a - b) * (3 * a - b) = 9 * (a * a) - 6 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have haa : 3 * a * (3 * a) = 9 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 3 a, ← Int.mul_assoc]; omega
    have hab1 : 3 * a * b = 3 * (a * b) := Int.mul_assoc 3 a b
    have hab2 : b * (3 * a) = 3 * (a * b) := by
      rw [Int.mul_left_comm, Int.mul_comm b a]
    rw [haa, hab1, hab2]; omega
  have heq : (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) = (3 * a - b) * (3 * a - b) := by
    rw [h1, h2]; omega
  refine ⟨heq, ?_⟩
  rw [heq]
  exact int_sq_nonneg (3 * a - b)
