-- Prove2me | solution 2 for SumProduct.measurableSet_unitBox
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:18.764358+00:00
-- url     : https://prove2.me/submissions/b0af4c46-2fb6-40ab-88ab-4836d1a08a51

import Mathlib
import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open scoped Classical
open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
theorem solution {K : Type*} [Field K] [NumberField K] (r : ℝ) :
    MeasurableSet (unitBox K r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold unitBox; first | fun_prop | continuity | measurability | simp_all | aesop)
