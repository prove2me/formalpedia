-- Prove2me | solution 1 for BarnardSteinerbergerSharp.miracle_I2_delta_cancels
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:49:13.784305+00:00
-- url     : https://prove2.me/submissions/396cf4e9-2173-435c-943c-3992d4e32854

theorem solution (A2 d half : Int) :
    2 * (2 * A2 * d + A2 * (half - 2 * d)) = 2 * A2 * half := by
  rw [Int.mul_sub, Int.mul_add]
  have h1 : A2 * (2 * d) = 2 * A2 * d := by ac_rfl
  have h2 : 2 * (A2 * half) = 2 * A2 * half := by ac_rfl
  omega
