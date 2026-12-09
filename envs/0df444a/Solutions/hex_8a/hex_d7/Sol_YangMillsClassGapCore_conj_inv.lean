-- Prove2me | solution 1 for YangMillsClassGapCore.conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:31:35.676453+00:00
-- url     : https://prove2.me/submissions/63838d2b-3089-4436-83f0-6810c14ddaa0

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_24.hex_af.Thm_YangMillsClassGapCore_group_inv_inv
import Theorems.hex_9d.hex_32.Thm_YangMillsClassGapCore_group_inv_mul

open YangMillsClassGapCore

theorem solution {G : Type} (grp : GroupOps G) (u q : G) :
    grp.inv (conj grp u q) = conj grp u (grp.inv q) := by
  unfold conj
  rw [group_inv_mul, group_inv_mul, group_inv_inv, grp.mul_assoc]
