-- Prove2me | solution 3 for AaronsonAmbainis.Row.sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:21.623667+00:00
-- url     : https://prove2.me/submissions/06a00df3-4972-4547-9c9a-3d1d08f705fd

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_32.hex_66.Def_AaronsonAmbainis_Row_Chi
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Row
open Finset
theorem solution : sgn true = -1 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sgn; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
