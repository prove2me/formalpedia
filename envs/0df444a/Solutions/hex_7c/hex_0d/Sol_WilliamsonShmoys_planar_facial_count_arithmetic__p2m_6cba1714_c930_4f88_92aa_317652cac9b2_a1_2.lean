-- Prove2me | solution 2 for WilliamsonShmoys.planar_facial_count_arithmetic__p2m_6cba1714_c930_4f88_92aa_317652cac9b2_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:41.029452+00:00
-- url     : https://prove2.me/submissions/8bf0e843-e1b7-4864-bad6-931f17109993

import Mathlib

set_option autoImplicit false
theorem solution
    (n m f : ℕ)
    (heuler : n + f = m + 2)
    (htri : 3 * f = 2 * m) :
    3 * n ≤ m + 6 := by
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
