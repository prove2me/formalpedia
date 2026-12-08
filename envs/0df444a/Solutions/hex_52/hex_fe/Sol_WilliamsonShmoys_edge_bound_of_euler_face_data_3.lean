-- Prove2me | solution 3 for WilliamsonShmoys.edge_bound_of_euler_face_data
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:15.695756+00:00
-- url     : https://prove2.me/submissions/c82853d8-67d4-48e0-aa4f-602c0e929f0a

import Mathlib

set_option autoImplicit false
theorem solution (v e f : ℕ) (hEuler : v + f = e + 2) (hFaceDegrees : 3 * f <= 2 * e) (hv : 3 <= v) : e <= 3 * v - 6 := by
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
