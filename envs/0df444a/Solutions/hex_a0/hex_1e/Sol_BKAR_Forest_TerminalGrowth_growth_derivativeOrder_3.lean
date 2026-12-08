-- Prove2me | solution 3 for BKAR.Forest.TerminalGrowth.growth_derivativeOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:11.239813+00:00
-- url     : https://prove2.me/submissions/18b6cc36-8f62-4895-b830-239d238148b7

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
  | (try unfold data.growth.derivativeOrder; try unfold data.order.reverse; first | rfl | ring | abel | norm_num | simp_all | grind)
