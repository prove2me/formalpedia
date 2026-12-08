-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_data_implies_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:13:44.486815+00:00
-- url     : https://prove2.me/submissions/bac4a04b-5c09-4444-95d7-172e8747d813

import Mathlib

set_option autoImplicit false
theorem solution
    {n m f c : ℕ}
    (hn : 3 ≤ n)
    (hm : 2 ≤ m)
    (heuler : n + f = m + c + 1)
    (hc : 1 ≤ c)
    (hdegree : 3 * f ≤ 2 * m) :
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
