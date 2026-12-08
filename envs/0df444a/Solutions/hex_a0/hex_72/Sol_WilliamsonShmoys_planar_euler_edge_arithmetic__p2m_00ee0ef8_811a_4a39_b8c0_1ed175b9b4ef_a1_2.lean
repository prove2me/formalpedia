-- Prove2me | solution 2 for WilliamsonShmoys.planar_euler_edge_arithmetic__p2m_00ee0ef8_811a_4a39_b8c0_1ed175b9b4ef_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:38.157762+00:00
-- url     : https://prove2.me/submissions/61e71ec1-06a5-4f0f-b65d-cb59d652efa3

import Mathlib

set_option autoImplicit false
theorem solution (n m f : ℕ)
    (hn : 3 ≤ n)
    (heuler : n + f = m + 2)
    (hboundary : 3 * f ≤ 2 * m) :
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
