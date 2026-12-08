-- Prove2me | solution 2 for WilliamsonShmoys.planar_edge_bound_from_face_count_data
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:05.774641+00:00
-- url     : https://prove2.me/submissions/07e84706-fceb-449f-9d25-ceb9c5f42904

import Mathlib

set_option autoImplicit false
theorem solution
    (n m f b : ℕ)
    (hEuler : n + f = m + 2)
    (hBoundary : b = 2 * m)
    (hIncidences : 3 * f ≤ b) :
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
