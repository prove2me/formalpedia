-- Prove2me | solution 3 for Scott1982.InfoSys.treeUnfold_atom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:31.765515+00:00
-- url     : https://prove2.me/submissions/51913bd7-d52e-433d-9bda-c9fdd5aba986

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
theorem solution (x : α) : treeUnfold A (.atom x) = SumToken.left x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
