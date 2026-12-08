-- Prove2me | solution 2 for WilliamsonShmoys.planar_edge_bound_from_face_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:51.781684+00:00
-- url     : https://prove2.me/submissions/4f49cbe8-8954-4a70-ad9b-fee6fc4367ba

import Mathlib
theorem solution
    (n e f : ℕ)
    (hEuler : n + f = e + 2)
    (hFaceIncidence : 3 * f ≤ 2 * e) :
    e + 6 ≤ 3 * n := by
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
