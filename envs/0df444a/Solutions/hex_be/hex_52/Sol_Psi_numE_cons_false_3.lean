-- Prove2me | solution 3 for Psi.numE_cons_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:18.584023+00:00
-- url     : https://prove2.me/submissions/abd444f5-621f-4132-8af2-dfc65a1c6920

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi
theorem solution (t : List Bool) : numE (false :: t) = numE t + 1 := by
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
  | (try unfold numE; first | rfl | ring | abel | norm_num | simp_all | grind)
