-- Prove2me | solution 3 for Csg.skirmishK_hide_hide_wait
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:35.152637+00:00
-- url     : https://prove2.me/submissions/9f021d25-341f-48bb-a916-9252a75aeb3b

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution : skirmishCSG.K .hide .hide .wait = PMF.pure .hide := by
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
  | (try unfold skirmishCSG.K; try unfold wait; try unfold PMF.pure; first | rfl | ring | abel | norm_num | simp_all | grind)
