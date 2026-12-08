-- Prove2me | solution 2 for BKAR.Forest.TerminalGrowth.cons_terminal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:44.75931+00:00
-- url     : https://prove2.me/submissions/4e7413fd-3d80-42c5-84df-ed44cf699f7b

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
    (cons h tail).terminal = tail.terminal := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
