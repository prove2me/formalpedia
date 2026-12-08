-- Prove2me | solution 3 for Psi.numE_cons_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:46.298144+00:00
-- url     : https://prove2.me/submissions/e4eeab0c-249e-4bb1-9cae-dd8aa5ff0bfa

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi
theorem solution (t : List Bool) : numE (true :: t) = numE t := by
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
