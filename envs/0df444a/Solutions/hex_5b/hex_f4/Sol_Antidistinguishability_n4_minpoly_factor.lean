-- Prove2me | solution 1 for Antidistinguishability.n4_minpoly_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:48:06.018607+00:00
-- url     : https://prove2.me/submissions/d16407d4-2c92-4c23-b267-56bef68afe70

namespace Antidistinguishability

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (t : Int) :
    2 * (t * t * t * t) + 4 * (t * t * t) - 2 * t - 1
      = 2 * ((t * t + t) * (t * t + t)) - 2 * (t * t + t) - 1 := by
  rw [int_sq_add (t * t) t]
  have ha : (t * t) * (t * t) = t * t * t * t := by ac_rfl
  have hb : (t * t) * t = t * t * t := by ac_rfl
  rw [ha, hb]
  omega
