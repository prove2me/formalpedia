-- Prove2me | solution 2 for BKAR.Forest.TerminalGrowth.cons_growth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:50.313485+00:00
-- url     : https://prove2.me/submissions/f4c8d2cb-6b3b-48fc-8e00-7626872122fb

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
    (cons h tail).growth = h.consGrowth tail.growth := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
