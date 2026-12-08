-- Prove2me | solution 3 for Csg.combine_hiderC_hider
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:30.988315+00:00
-- url     : https://prove2.me/submissions/514b9d1d-48df-4354-a2ca-3c7937341aa2

import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
import Definitions.hex_8e.hex_6f.Def_Csg_Coalition
import Definitions.hex_d2.hex_77.Def_Csg_SkirmishFeintCoalition
set_option autoImplicit true
open Csg
theorem solution (aC : NCSG.CoalitionAction SkirmishAction hiderC)
    (aC' : NCSG.ComplementAction SkirmishAction hiderC) :
    NCSG.combine hiderC aC aC' SkirmishPlayer.hider = hiderSingletonEquiv aC := by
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
  | (try unfold NCSG.combine; try unfold SkirmishPlayer.hider; first | rfl | ring | abel | norm_num | simp_all | grind)
