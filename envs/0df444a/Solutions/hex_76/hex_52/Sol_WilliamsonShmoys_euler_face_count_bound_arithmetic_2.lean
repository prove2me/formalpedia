-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_count_bound_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:41.247584+00:00
-- url     : https://prove2.me/submissions/ec1e5318-9314-4b46-8719-1d850660def0

import Mathlib

set_option autoImplicit false
theorem solution
    (m n f : ℕ)
    (hEuler : m + 2 = n + f)
    (hFaces : 3 * f ≤ 2 * m) :
    m + 6 ≤ 3 * n := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
