-- Prove2me | solution 3 for BKAR.Forest.TerminalGrowth.support_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:07:47.619799+00:00
-- url     : https://prove2.me/submissions/9a4959d0-c2e0-4bf5-8b6a-2df840188e8f

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
import Theorems.hex_17.hex_1c.Thm_BKAR_Forest_OrderedGrowth_support_edges
import Theorems.hex_85.hex_af.Thm_BKAR_Forest_support_edges

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.TerminalGrowth
variable {F : Forest V}
theorem solution (data : TerminalGrowth F) :
    data.support.edges = data.terminal.edges := by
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
  | (try unfold data.support.edges; try unfold data.terminal.edges; first | rfl | ring | abel | norm_num | simp_all | grind)
