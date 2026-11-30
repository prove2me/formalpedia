-- Prove2me | solution 2 for Scott1982.InfoSys.lamUnfold_atom
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T14:57:16.864359+00:00
-- url     : https://prove2.me/submissions/19e0f367-3a0d-4a44-8e74-d6b8fd946a8d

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
    lamUnfold A ⟨.atom x, trivial⟩ = SumToken.left x := rfl
