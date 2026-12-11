-- Prove2me | solution 1 for SphericalTomaszewskiAll24.cs_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:51:02.969961+00:00
-- url     : https://prove2.me/submissions/c49a1ab2-d4a9-4b93-9f7f-abf4c059ff26

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (x y A B D : Int) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : D * D ≤ A * B) :
    (x * y + D) * (x * y + D) ≤ (x * x + A) * (y * y + B) := by
  have hS : 0 ≤ x*x*B + y*y*A := by nlinarith [mul_nonneg (mul_self_nonneg x) hB, mul_nonneg (mul_self_nonneg y) hA]
  have h1 : (2*x*y*D)^2 ≤ (x*x*B + y*y*A)^2 := by
    have : (2*x*y*D)^2 = 4*(x*y)^2*(D*D) := by ring
    rw [this]
    have h2 : (x*y)^2*(D*D) ≤ (x*y)^2*(A*B) := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    nlinarith [sq_nonneg (x*x*B - y*y*A)]
  have h3 := abs_le_of_sq_le_sq' h1 hS
  nlinarith [h3.1, h3.2]
