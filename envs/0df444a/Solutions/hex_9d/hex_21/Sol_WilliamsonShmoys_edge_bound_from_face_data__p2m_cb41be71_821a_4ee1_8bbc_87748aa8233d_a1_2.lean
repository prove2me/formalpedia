-- Prove2me | solution 2 for WilliamsonShmoys.edge_bound_from_face_data__p2m_cb41be71_821a_4ee1_8bbc_87748aa8233d_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:52.348536+00:00
-- url     : https://prove2.me/submissions/adb881c5-598a-4851-9a78-be529b72fba2

import Mathlib

set_option autoImplicit false
theorem solution (v e f : ℕ) (heuler : v + f = e + 2) (hfaces : 3 * f <= 2 * e) : e + 6 <= 3 * v := by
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
