-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_arithmetic__p2m_849752b4_78ce_4d07_98c6_f3ea971ec2cd_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:05.761686+00:00
-- url     : https://prove2.me/submissions/bd70f576-0b37-4e76-93f6-628500765177

import Mathlib

set_option autoImplicit false
theorem solution
    (n m f : ℕ)
    (hn : 3 ≤ n)
    (hEuler : (n : ℤ) - (m : ℤ) + (f : ℤ) = 2)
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
