-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_arithmetic__p2m_98ef7ab8_2597_47ef_b994_1be56f6b94b5_a6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:20:10.776479+00:00
-- url     : https://prove2.me/submissions/a39c81f0-2af9-474b-915f-740260384aae

import Mathlib

set_option autoImplicit false
theorem solution {n m : Nat} (hdata : ∃ f : Nat, n + f = m + 2 ∧ 3 * f ≤ 2 * m) (hn : 3 ≤ n) : (m : Int) ≤ 3 * (n : Int) - 6 := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
