-- Prove2me | solution 3 for ShannonColouring.card_shannonTriangleEdge_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:45.800783+00:00
-- url     : https://prove2.me/submissions/c771cb2a-737e-44fc-8227-700de7eff8c2

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : Fintype.card (ShannonTriangleEdge 2) = 3 := by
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
  | (try unfold Fintype.card; try unfold ShannonTriangleEdge; first | rfl | omega | ring | norm_num | simp_all | grind)
