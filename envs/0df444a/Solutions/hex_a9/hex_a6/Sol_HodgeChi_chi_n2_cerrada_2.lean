-- Prove2me | solution 2 for HodgeChi.chi_n2_cerrada
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:33:47.062742+00:00
-- url     : https://prove2.me/submissions/f0625c7f-acd4-4ceb-b184-ca5fab992869

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution (d : ℚ) :
    (1 - d) ^ 4 - 1 + 4 * d = (d ^ 3 - 4 * d ^ 2 + 6 * d) * d := by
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
