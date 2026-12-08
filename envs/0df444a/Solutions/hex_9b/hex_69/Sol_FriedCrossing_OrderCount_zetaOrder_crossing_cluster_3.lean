-- Prove2me | solution 3 for FriedCrossing.OrderCount.zetaOrder_crossing_cluster
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:43.534117+00:00
-- url     : https://prove2.me/submissions/5e954421-8d57-4d2f-b0aa-650497e4aca6

import Definitions.hex_b2.hex_f7.Def_B1s_fried_statement_defs_9_14
import Definitions.hex_01.hex_bb.Def_B1s_fried_crossing_9_03
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix
open FriedCrossing.OrderCount
variable {K : Type*} [Field K] {V₁ V₂ V₃ : Type*}
  [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
  [AddCommGroup V₃] [Module K V₃]
theorem solution : zetaOrder ![0, 1, 2, 1, 0] = 0 := by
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
  | (try unfold zetaOrder; first | rfl | ring | abel | norm_num | simp_all | grind)
