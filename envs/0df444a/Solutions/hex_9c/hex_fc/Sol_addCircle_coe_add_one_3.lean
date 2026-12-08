-- Prove2me | solution 3 for addCircle_coe_add_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:20.75373+00:00
-- url     : https://prove2.me/submissions/b1b624a2-8cca-4c61-986e-1ae94db372e5

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
set_option autoImplicit true
open Set
noncomputable section
theorem solution (x : ℝ) :
    ((x + 1 : ℝ) : AddCircle (1:ℝ)) = (x : AddCircle (1:ℝ)) := by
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
