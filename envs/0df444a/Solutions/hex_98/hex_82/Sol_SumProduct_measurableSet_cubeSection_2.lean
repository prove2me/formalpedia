-- Prove2me | solution 2 for SumProduct.measurableSet_cubeSection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.670043+00:00
-- url     : https://prove2.me/submissions/aa2a2451-d66c-41f1-b223-c842a84ecb11

import Mathlib
import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_84.hex_4e.Def_SumProduct_CubeSection
set_option autoImplicit true
open MeasureTheory
open scoped Pointwise
open SumProduct
variable {ι : Type*} [Fintype ι]
theorem solution (r : ℝ) : MeasurableSet (cubeSection ι r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cubeSection; first | fun_prop | continuity | measurability | simp_all | aesop)
