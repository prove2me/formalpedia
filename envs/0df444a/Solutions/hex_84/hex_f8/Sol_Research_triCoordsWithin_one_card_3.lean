-- Prove2me | solution 3 for Research.triCoordsWithin_one_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:31.819538+00:00
-- url     : https://prove2.me/submissions/c67d97de-7260-4230-8119-cda65f4f354b

module
public import Definitions.hex_5b.hex_77.Def_Research_Basic
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
set_option autoImplicit true
@[expose] public section
public section
open Research
theorem solution : (triCoordsWithin 1).card = 6 := by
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
  | (try unfold triCoordsWithin; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
