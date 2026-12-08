-- Prove2me | solution 3 for Psi.filterF_replicate_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:09.683917+00:00
-- url     : https://prove2.me/submissions/a9c323e4-2fdf-40b2-8e2b-a732bf1b776e

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution (n : Nat) :
    ((List.replicate n false).filter (· = false)).length = n := by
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
  | (try unfold List.replicate; try unfold false; try unfold filter; first | rfl | ring | abel | norm_num | simp_all | grind)
