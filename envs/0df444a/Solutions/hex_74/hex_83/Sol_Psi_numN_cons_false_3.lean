-- Prove2me | solution 3 for Psi.numN_cons_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:46.344264+00:00
-- url     : https://prove2.me/submissions/273fbbaa-6165-457a-a887-ae87732caf91

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi
theorem solution (t : List Bool) : numN (false :: t) = numN t := by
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
  | (try unfold numN; first | rfl | ring | abel | norm_num | simp_all | grind)
