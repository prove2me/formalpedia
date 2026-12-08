-- Prove2me | solution 2 for WilliamsonShmoys.face_count_arithmetic__p2m_57c3e2f0_3143_4ad3_84d0_92c0d48df09b_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:35.398483+00:00
-- url     : https://prove2.me/submissions/9f43ff41-0c57-40cf-b14e-f108ebefbb05

import Mathlib

set_option autoImplicit false
theorem solution (n m f : Nat) (hn : 3 ≤ n)
    (hEuler : n + f = m + 2)
    (hFaces : 3 * f ≤ 2 * m) :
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
