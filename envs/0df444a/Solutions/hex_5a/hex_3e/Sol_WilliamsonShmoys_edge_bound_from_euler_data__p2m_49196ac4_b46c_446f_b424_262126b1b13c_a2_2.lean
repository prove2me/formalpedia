-- Prove2me | solution 2 for WilliamsonShmoys.edge_bound_from_euler_data__p2m_49196ac4_b46c_446f_b424_262126b1b13c_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:29.930107+00:00
-- url     : https://prove2.me/submissions/b2dcb2db-7115-4664-a032-aefe62afb5f6

import Mathlib

set_option autoImplicit false
theorem solution (n m' f : ℕ) (hn : 3 ≤ n) (hm : n + f = m' + 2) (hf : 3 * f ≤ 2 * m') : m' ≤ 3 * n - 6 := by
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
