-- Prove2me | solution 3 for Scott1982.InfoSys.lamUnfold_atom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:23.304641+00:00
-- url     : https://prove2.me/submissions/5ff83238-d2c6-4d2b-9cfb-ad16f1735582

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
theorem solution (x : α) :
    lamUnfold A ⟨.atom x, trivial⟩ = SumToken.left x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
