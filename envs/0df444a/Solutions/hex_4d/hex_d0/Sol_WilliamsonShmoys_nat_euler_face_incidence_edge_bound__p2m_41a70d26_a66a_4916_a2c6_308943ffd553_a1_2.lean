-- Prove2me | solution 2 for WilliamsonShmoys.nat_euler_face_incidence_edge_bound__p2m_41a70d26_a66a_4916_a2c6_308943ffd553_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:42.706473+00:00
-- url     : https://prove2.me/submissions/4c1fc5d5-101e-416b-8eca-31f09cbdc2c1

import Mathlib

set_option autoImplicit false
theorem solution
    (n m f : Nat) (hn : 3 ≤ n)
    (heuler : n + f = m + 2)
    (hinc : 3 * f ≤ 2 * m) :
    m ≤ 3 * n - 6 := by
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
