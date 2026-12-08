-- Prove2me | solution 2 for HodgeChi.chi_n3_cerrada
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:29:18.301775+00:00
-- url     : https://prove2.me/submissions/4e223a64-e083-4db3-ba4e-59485571b7f1

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution (d : ℚ) :
    (1 - d) ^ 5 - 1 + 5 * d = (10 * d - 10 * d ^ 2 + 5 * d ^ 3 - d ^ 4) * d := by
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
