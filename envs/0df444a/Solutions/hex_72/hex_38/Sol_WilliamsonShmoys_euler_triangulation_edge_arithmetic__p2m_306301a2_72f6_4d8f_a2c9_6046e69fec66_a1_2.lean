-- Prove2me | solution 2 for WilliamsonShmoys.euler_triangulation_edge_arithmetic__p2m_306301a2_72f6_4d8f_a2c9_6046e69fec66_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:42.249639+00:00
-- url     : https://prove2.me/submissions/409f7d60-ba05-43b5-91f6-4518815e0305

import Mathlib
theorem solution
    (n e f : ℕ)
    (hn : 3 <= n)
    (hEuler : (n : ℤ) - (e : ℤ) + (f : ℤ) = 2)
    (htri : 3 * f = 2 * e) :
    e + 6 <= 3 * n := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
