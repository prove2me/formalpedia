-- Prove2me | solution 2 for ULHC.Edge.hi_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:14.942659+00:00
-- url     : https://prove2.me/submissions/4649c1d0-88a7-467d-8187-a7faa1ec0b00

import Mathlib
import Definitions.hex_d0.hex_0c.Def_ULHC_Grid
set_option autoImplicit true
open ULHC
theorem solution (d : Dir) (p : Pt) : (Edge.mk d p).hi = p := by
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
  | (try unfold Edge.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
