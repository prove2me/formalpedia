-- Prove2me | solution 1 for BesselTuranWronskianV3.positive_integral_kernel_cancellation_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:17:10.335404+00:00
-- url     : https://prove2.me/submissions/f3afc95b-5a47-4a6a-94fb-f99ee5b0e164

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution
    (s c M x y I0x I1x I2x I0y I1y I2y : Int)
    (hs : 0 < s) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hI1x : 0 < I1x) (hI2x : 0 < I2x) (hI1y : 0 < I1y) (hI2y : 0 < I2y)
    (hpyth : s * s + c * c = M * M)
    (hrecx : x * (I0x - I2x) = 2 * I1x)
    (hrecy : y * (I0y - I2y) = 2 * I1y) :
    (c * c * (x * I0x * I1y) + s * s * (y * I0y * I1x) - 2 * (M * M) * I1x * I1y =
      c * c * x * I2x * I1y + s * s * y * I2y * I1x) ∧
    (0 < c * c * x * I2x * I1y + s * s * y * I2y * I1x) := by
  refine ⟨by grind, ?_⟩
  have t1 : 0 < c * c * x * I2x * I1y :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hc hc) hx) hI2x) hI1y
  have t2 : 0 < s * s * y * I2y * I1x :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hs hs) hy) hI2y) hI1x
  omega
