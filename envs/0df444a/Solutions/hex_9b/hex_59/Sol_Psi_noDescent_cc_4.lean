-- Prove2me | solution 4 for Psi.noDescent_cc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:29:18.377614+00:00
-- url     : https://prove2.me/submissions/7503dde2-3917-4624-92bc-cc83380a12e3

import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
import Definitions.hex_5d.hex_d4.Def_RequestProject_Psi_Inverse
set_option autoImplicit true
open Psi
theorem solution (x y : Bool) (r : List Bool) :
    noDescent (x :: y :: r) = ((!x || y) && noDescent (y :: r)) := by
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
