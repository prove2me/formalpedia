-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_data_implies_edge_bound__p2m_844ee2d0_ef82_4c36_8373_ea0ee656ba91_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:37.427001+00:00
-- url     : https://prove2.me/submissions/600d5b4a-08c2-4910-8f39-92b2eda0b6de

import Mathlib

set_option autoImplicit false
theorem solution
    (n m M f : ℕ) (hn : 3 ≤ n) (hm : m ≤ M)
    (heuler : n + f = M + 2) (hfaces : 3 * f ≤ 2 * M) :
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
