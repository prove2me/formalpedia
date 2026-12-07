-- Prove2me | solution 1 for Antidistinguishability.pentagon_cos_algebraic_relation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:49:44.106686+00:00
-- url     : https://prove2.me/submissions/15b03654-4e6e-418e-9494-b6f5165312a1

namespace Antidistinguishability

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (c : Int) (hc : 4 * (c * c) + 2 * c - 1 = 0) :
    (4 * c + 1) * (4 * c + 1) = 5 := by
  rw [int_sq_add (4 * c) 1]
  have h1 : (4 * c) * (4 * c) = 16 * (c * c) := by
    calc (4 * c) * (4 * c) = (4 * 4) * (c * c) := by ac_rfl
      _ = 16 * (c * c) := rfl
  have h2 : (4 * c) * 1 = 4 * c := Int.mul_one _
  have h3 : (1 : Int) * 1 = 1 := rfl
  rw [h1, h2, h3]
  omega
