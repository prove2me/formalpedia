-- Prove2me | solution 1 for Antidistinguishability.boundB_crossing_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:51:05.6313+00:00
-- url     : https://prove2.me/submissions/17a3e77b-7305-464e-9141-2620f41f7a42

namespace Antidistinguishability

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (t : Int) :
    9 * ((1 - t) * (1 - t)) + 24 * t * (1 - 5 * t) - 9
      = 6 * t - 111 * (t * t) := by
  rw [int_sq_sub 1 t, Int.mul_sub]
  simp only [Int.one_mul, Int.mul_one]
  have h1 : 24 * t * (5 * t) = 120 * (t * t) := by
    calc 24 * t * (5 * t) = (24 * 5) * (t * t) := by ac_rfl
      _ = 120 * (t * t) := rfl
  rw [h1]
  omega
