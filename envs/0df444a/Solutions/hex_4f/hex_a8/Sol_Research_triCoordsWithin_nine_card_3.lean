-- Prove2me | solution 3 for Research.triCoordsWithin_nine_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:31.838979+00:00
-- url     : https://prove2.me/submissions/35f7ccf6-525d-4c39-a58a-43bc5f91992c

module
public import Definitions.hex_5b.hex_77.Def_Research_Basic
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
set_option autoImplicit true
@[expose] public section
public section
open Research
theorem solution : (triCoordsWithin 9).card = 36 := by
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
