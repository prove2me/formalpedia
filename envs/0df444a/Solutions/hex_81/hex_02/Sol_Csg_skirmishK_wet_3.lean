-- Prove2me | solution 3 for Csg.skirmishK_wet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:38.444209+00:00
-- url     : https://prove2.me/submissions/3ab46521-786b-446e-a4a9-b64933ff98b8

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution (a1 : SoldierMove) (a2 : SniperMove) :
    skirmishCSG.K .wet a1 a2 = PMF.pure .wet := by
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
  | (try unfold skirmishCSG.K; try unfold wet; try unfold PMF.pure; first | rfl | ring | abel | norm_num | simp_all | grind)
