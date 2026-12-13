-- Prove2me | solution 2 for Sabidussi.localDifference_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:40.055149+00:00
-- url     : https://prove2.me/submissions/4b87b90f-df90-41b8-8736-e0122e1ebd90

import Mathlib
import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
import Definitions.hex_d0.hex_85.Def_Sabidussi_LocalPattern
set_option autoImplicit true
open Sabidussi
open scoped BigOperators
theorem solution (c : Fin 3) :
    localDifference 1 c = tripleDifference (choiceColor c) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold localDifference; try unfold tripleDifference; try unfold choiceColor; first | rfl | simp_all | ring | omega | grind | aesop)
