-- Prove2me | solution 3 for BKAR.Forest.TerminalGrowth.cons_order
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:37:25.300969+00:00
-- url     : https://prove2.me/submissions/d4f20bda-281a-4737-a2b1-40e7f0bf7048

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.TerminalGrowth
variable {F : Forest V}
theorem solution {e : Edge V} (h : ActiveExtension F e)
    (tail : TerminalGrowth h.forest) :
    (cons h tail).order = e :: tail.order := by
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
  | (try unfold tail.order; first | rfl | ring | abel | norm_num | simp_all | grind)
