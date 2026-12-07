-- Prove2me | solution 2 for FriedCrossing.OrderCount.zetaOrder_crossing_cluster
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:07.739779+00:00
-- url     : https://prove2.me/submissions/c73acda4-2e40-4d63-8c89-e09d8696fe29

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
