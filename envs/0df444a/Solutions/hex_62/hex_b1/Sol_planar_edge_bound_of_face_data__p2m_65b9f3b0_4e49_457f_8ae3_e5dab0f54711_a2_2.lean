-- Prove2me | solution 2 for planar_edge_bound_of_face_data__p2m_65b9f3b0_4e49_457f_8ae3_e5dab0f54711_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:42.934868+00:00
-- url     : https://prove2.me/submissions/a3b8feda-9646-4d42-8250-1dfdc098f4f6

import Mathlib

set_option autoImplicit false
theorem solution
    (n f m : Nat) (hn : 3 ≤ n)
    (heuler : n + f = m + 2)
    (hfaces : 3 * f ≤ 2 * m) :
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
