-- Prove2me | solution 3 for Csg.combine_hiderC_thrower
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:05:34.861746+00:00
-- url     : https://prove2.me/submissions/c6ff5215-3179-4e80-8249-a426935a9fd0

import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
import Definitions.hex_8e.hex_6f.Def_Csg_Coalition
import Definitions.hex_d2.hex_77.Def_Csg_SkirmishFeintCoalition
set_option autoImplicit true
open Csg
theorem solution (aC : NCSG.CoalitionAction SkirmishAction hiderC)
    (aC' : NCSG.ComplementAction SkirmishAction hiderC) :
    NCSG.combine hiderC aC aC' SkirmishPlayer.thrower = throwerComplementEquiv aC' := by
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
  | (try unfold NCSG.combine; try unfold SkirmishPlayer.thrower; try unfold throwerComplementEquiv; first | rfl | ring | abel | norm_num | simp_all | grind)
