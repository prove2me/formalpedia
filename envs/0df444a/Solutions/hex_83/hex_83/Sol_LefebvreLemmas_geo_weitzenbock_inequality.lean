-- Prove2me | solution 1 for LefebvreLemmas.geo_weitzenbock_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:03:02.139882+00:00
-- url     : https://prove2.me/submissions/53356cfb-3073-4197-84f2-2c2d23978935

import Mathlib

set_option autoImplicit false
theorem solution (A B C : ℝ × ℝ) :
    2 * Real.sqrt 3 * |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| ≤
      ((B.1 - C.1) ^ 2 + (B.2 - C.2) ^ 2) + ((C.1 - A.1) ^ 2 + (C.2 - A.2) ^ 2) +
        ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) := by
  let u := B.1 - A.1
  let v := B.2 - A.2
  let w := C.1 - A.1
  let z := C.2 - A.2
  have cert (s : ℝ) (hs : s^2 = 3) : 2*s*(u*z-v*w) ≤ (u-w)^2+(v-z)^2+w^2+z^2+u^2+v^2 := by
    have hid : 2*((u-w)^2+(v-z)^2+w^2+z^2+u^2+v^2 - 2*s*(u*z-v*w)) = (2*w-u+s*v)^2+(2*z-v-s*u)^2 := by
      linear_combination -(u^2+v^2)*hs
    linarith [sq_nonneg (2*w-u+s*v), sq_nonneg (2*z-v-s*u)]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h₁ := cert (Real.sqrt 3) hs
  have h₂ := cert (-Real.sqrt 3) (by simpa using hs)
  change 2 * Real.sqrt 3 * |u*z-v*w| ≤ _
  rcases le_total 0 (u*z-v*w) with h|h
  · rw [abs_of_nonneg h]
    dsimp [u,v,w,z] at *
    linarith only [h₁]
  · rw [abs_of_nonpos h]
    dsimp [u,v,w,z] at *
    linarith only [h₂]
