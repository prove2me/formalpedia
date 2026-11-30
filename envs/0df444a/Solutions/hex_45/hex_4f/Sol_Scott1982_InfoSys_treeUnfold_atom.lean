-- Prove2me | solution 1 for Scott1982.InfoSys.treeUnfold_atom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:48.599977+00:00
-- url     : https://prove2.me/submissions/dd0c98ce-5b14-4bdb-9e15-c6d0269dc19b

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
namespace Scott1982.InfoSys
theorem _root_.solution (x : α) : treeUnfold A (.atom x) = SumToken.left x := rfl
end Scott1982.InfoSys
