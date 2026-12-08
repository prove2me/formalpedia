-- Prove2me | solution 3 for Csg.skirmishK_hide_hide_throw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:35.378099+00:00
-- url     : https://prove2.me/submissions/99667f5a-1eae-4108-90a2-1975a696e5f1

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution : skirmishCSG.K .hide .hide .throw = PMF.pure .home := by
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
  | (try unfold skirmishCSG.K; try unfold throw; try unfold PMF.pure; first | rfl | ring | abel | norm_num | simp_all | grind)
