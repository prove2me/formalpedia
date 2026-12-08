-- Prove2me | solution 3 for HodgeChi.genero_cubica_es_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:06.91537+00:00
-- url     : https://prove2.me/submissions/f58d0957-4b76-42b2-af42-c800deddc045

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution : pg 2 1 = 1 := by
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
