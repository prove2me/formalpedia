-- Prove2me | solution 3 for Psi.numNBeforeDD_cons_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:33:53.988699+00:00
-- url     : https://prove2.me/submissions/16ef7df0-b272-42ac-9489-efaded73e740

import Definitions.hex_5d.hex_d4.Def_RequestProject_Psi_Inverse
import Definitions.hex_42.hex_76.Def_RequestProject_Psi_Bijection
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) :
    numNBeforeDD (true :: r) = numNBeforeDD r + 1 := by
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
  | (try unfold numNBeforeDD; first | rfl | ring | abel | norm_num | simp_all | grind)
