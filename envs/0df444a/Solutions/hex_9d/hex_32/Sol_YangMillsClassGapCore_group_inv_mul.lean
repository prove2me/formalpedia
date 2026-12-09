-- Prove2me | solution 1 for YangMillsClassGapCore.group_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:31:01.83277+00:00
-- url     : https://prove2.me/submissions/0109fbf0-8a9f-4ad5-a2dc-361787bf131f

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_48.hex_14.Thm_YangMillsClassGapCore_group_mul_left_cancel

open YangMillsClassGapCore

theorem solution {G : Type} (grp : GroupOps G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by
  apply group_mul_left_cancel grp (a := grp.mul a b)
  rw [grp.mul_right_inv]
  rw [grp.mul_assoc, ← grp.mul_assoc b (grp.inv b) (grp.inv a), grp.mul_right_inv,
      grp.one_mul, grp.mul_right_inv]
