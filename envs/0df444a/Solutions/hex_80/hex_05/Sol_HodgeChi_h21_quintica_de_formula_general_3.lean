-- Prove2me | solution 3 for HodgeChi.h21_quintica_de_formula_general
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:38.512575+00:00
-- url     : https://prove2.me/submissions/cc74d06d-5a6b-409b-83c4-0f8cfff94982

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution :
    (4 - chi3 5) / 2 - (pg 4 3 : Int) = 101 := by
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
