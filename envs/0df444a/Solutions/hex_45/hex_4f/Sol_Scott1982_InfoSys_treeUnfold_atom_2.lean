-- Prove2me | solution 2 for Scott1982.InfoSys.treeUnfold_atom
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:01:50.772563+00:00
-- url     : https://prove2.me/submissions/a932a71d-31ee-4d64-998e-c96d771f0656

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_1a.hex_f0.Def_Scott1982_Factoid81
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem solution (x : α) : treeUnfold A (.atom x) = SumToken.left x := rfl
