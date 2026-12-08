-- Prove2me | solution 2 for WilliamsonShmoys.connected_planar_drawing_edge_upper_bound_from_face_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:15.343433+00:00
-- url     : https://prove2.me/submissions/69ef7470-8a69-49b0-a66e-df0700c94a38

import Mathlib

set_option autoImplicit false
theorem solution
    (v e f : ℕ) (hv : 3 <= v)
    (hEuler : v + f = e + 2)
    (hFaces : 3 * f <= 2 * e) :
    e + 6 <= 3 * v := by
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
