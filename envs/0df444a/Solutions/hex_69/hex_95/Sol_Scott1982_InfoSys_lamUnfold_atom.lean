-- Prove2me | solution 1 for Scott1982.InfoSys.lamUnfold_atom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:45.568517+00:00
-- url     : https://prove2.me/submissions/7b868379-4bd4-4433-836a-759a9001afa7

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
namespace Scott1982.InfoSys
theorem _root_.solution (x : α) :
    lamUnfold A ⟨.atom x, trivial⟩ = SumToken.left x := rfl
end Scott1982.InfoSys
