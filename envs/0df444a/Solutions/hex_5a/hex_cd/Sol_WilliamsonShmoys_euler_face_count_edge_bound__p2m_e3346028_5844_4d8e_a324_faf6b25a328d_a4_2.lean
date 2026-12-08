-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_count_edge_bound__p2m_e3346028_5844_4d8e_a324_faf6b25a328d_a4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:05:31.664671+00:00
-- url     : https://prove2.me/submissions/0fdade1b-6aba-4d40-b84f-4df068bf9596

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

open WilliamsonShmoys
theorem solution
    {V : Type} [Fintype V]
    (M : SimpleGraph V)
    (F : Type) [Fintype F]
    (hEuler : Fintype.card V + Fintype.card F = M.edgeSet.ncard + 2)
    (hInc : 3 * Fintype.card F <= 2 * M.edgeSet.ncard) :
    M.edgeSet.ncard + 6 <= 3 * Fintype.card V := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold M.edgeSet.ncard; try unfold Fintype.card; first | rfl | omega | ring | norm_num | simp_all | grind)
