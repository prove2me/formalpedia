-- Prove2me | solution 3 for Research.triCoordsWithinThirtySix_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:49.621742+00:00
-- url     : https://prove2.me/submissions/6908f944-794a-46da-bc37-0e33621feecf

module
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
public import Definitions.hex_a3.hex_00.Def_Research_GlobalShellSix
set_option autoImplicit true
@[expose] public section
public section
open Research
set_option maxRecDepth 100000
attribute [local instance] Research.prodLexLinearOrder
theorem solution :
    triCoordsWithinThirtySix.card = 126 := by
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
  | (try unfold triCoordsWithinThirtySix.card; first | rfl | omega | ring | norm_num | simp_all | grind)
