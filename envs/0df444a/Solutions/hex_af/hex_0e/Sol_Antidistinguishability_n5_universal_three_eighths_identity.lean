-- Prove2me | solution 1 for Antidistinguishability.n5_universal_three_eighths_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:49:30.171961+00:00
-- url     : https://prove2.me/submissions/275c9bd3-d617-412d-84e5-bbd2f8c14cf9

namespace Antidistinguishability

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (t : Int) :
    4 * (2 * ((1 + t) * (1 + t) * (1 + t) * (1 + t) + 1 + t * t * t * t)
        - ((1 + t) * (1 + t) + t * t * ((1 + t) * (1 + t)) + t * t))
      = 12 * ((1 + t + t * t) * (1 + t + t * t)) := by
  have hstep : (1 + t) * (1 + t) * (1 + t) * (1 + t)
      = ((1 + t) * (1 + t)) * ((1 + t) * (1 + t)) := by ac_rfl
  rw [hstep]
  have h1 : (1 + t) * (1 + t) = 1 + 2 * t + t * t := by
    rw [int_sq_add 1 t]
    simp only [Int.one_mul]
  rw [h1, int_sq_add (1 + 2 * t) (t * t), int_sq_add 1 (2 * t)]
  have e1 : 1 * (2 * t) = 2 * t := Int.one_mul _
  have e2 : (2 * t) * (2 * t) = 4 * (t * t) := by
    calc (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
      _ = 4 * (t * t) := rfl
  have e3 : (1 + 2 * t) * (t * t) = t * t + 2 * (t * t * t) := by
    rw [Int.add_mul, Int.one_mul]
    have : 2 * t * (t * t) = 2 * (t * t * t) := by ac_rfl
    rw [this]
  have e4 : (t * t) * (t * t) = t * t * t * t := by ac_rfl
  have e5 : t * t * (1 + 2 * t + t * t) = t * t + 2 * (t * t * t) + t * t * t * t := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one]
    have p1 : t * t * (2 * t) = 2 * (t * t * t) := by ac_rfl
    have p2 : t * t * (t * t) = t * t * t * t := by ac_rfl
    rw [p1, p2]
  rw [e1, e2, e3, e4, e5]
  rw [int_sq_add (1 + t) (t * t), int_sq_add 1 t]
  have d1 : 1 * t = t := Int.one_mul _
  have d2 : (1 + t) * (t * t) = t * t + t * t * t := by
    rw [Int.add_mul, Int.one_mul]
    have : t * (t * t) = t * t * t := by ac_rfl
    rw [this]
  have d3 : (1 : Int) * 1 = 1 := rfl
  rw [d1, d2, d3, e4]
  omega
