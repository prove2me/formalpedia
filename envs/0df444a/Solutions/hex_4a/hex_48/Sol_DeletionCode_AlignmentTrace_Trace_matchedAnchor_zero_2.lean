-- Prove2me | solution 2 for DeletionCode.AlignmentTrace.Trace.matchedAnchor_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:39.12181+00:00
-- url     : https://prove2.me/submissions/297b574e-4777-4681-8bda-e73f90ab157c

import Mathlib
import Definitions.hex_1d.hex_a3.Def_DeletionCode_EditAlignment
import Definitions.hex_6c.hex_29.Def_DeletionCode_AlignmentTrace
set_option autoImplicit true
open DeletionCode DeletionCode.AlignmentTrace
open EditAlignment
open DeletionCode.AlignmentTrace.Trace
theorem solution (trace : Trace) : matchedAnchor trace 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold matchedAnchor; try unfold trace; first | rfl | simp_all | ring | omega | grind | aesop)
