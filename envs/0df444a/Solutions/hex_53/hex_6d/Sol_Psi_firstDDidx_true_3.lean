-- Prove2me | solution 3 for Psi.firstDDidx_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:44.536524+00:00
-- url     : https://prove2.me/submissions/f66e7828-49b6-400d-b136-2752c5449173

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) :
    firstDDidx (true :: r) = (firstDDidx r).map (· + 1) := by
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
  | (try unfold firstDDidx; try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
