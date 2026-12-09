-- Prove2me | solution 1 for Strehler2026.theorem_12_instances
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T17:41:01.671696+00:00
-- url     : https://prove2.me/submissions/83b64481-7357-42d5-a1ef-550cb15c95cc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Theorems.hex_2d.hex_fd.Thm_Strehler2026_theorem_12
import Mathlib.Tactic

open Strehler2026

theorem solution : a 33 = 715 ∧ a 65 = 2795 := by
  have h5 := theorem_12 5 (by norm_num)
  have h6 := theorem_12 6 (by norm_num)
  norm_num at h5 h6 ⊢
  constructor
  · omega
  · omega
