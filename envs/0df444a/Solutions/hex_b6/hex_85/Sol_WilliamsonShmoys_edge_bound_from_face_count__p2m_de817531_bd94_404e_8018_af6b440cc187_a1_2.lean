-- Prove2me | solution 2 for WilliamsonShmoys.edge_bound_from_face_count__p2m_de817531_bd94_404e_8018_af6b440cc187_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:37.371997+00:00
-- url     : https://prove2.me/submissions/540cc18b-8cfc-4579-8892-434bd63dedfe

import Mathlib
theorem solution (n e F B : Nat) (hCard : 3 ≤ n) (hEuler : n + F = e + 2) (hDarts : B = 2 * e) (hBoundary : 3 * F ≤ B) : e ≤ 3 * n - 6 := by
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
