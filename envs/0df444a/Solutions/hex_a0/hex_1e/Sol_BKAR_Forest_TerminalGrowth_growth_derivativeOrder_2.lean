-- Prove2me | solution 2 for BKAR.Forest.TerminalGrowth.growth_derivativeOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:37:22.233756+00:00
-- url     : https://prove2.me/submissions/53f1c404-cbac-4e7e-9379-f278345011c0

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
import Theorems.hex_d3.hex_a8.Thm_BKAR_EdgePath_IsSimplePath_reverse
import Theorems.hex_29.hex_80.Thm_BKAR_Forest_ActiveBranchData_growth_derivativeOrder

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.TerminalGrowth
variable {F : Forest V}
theorem solution (data : TerminalGrowth F) :
    data.growth.derivativeOrder = data.order.reverse := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
