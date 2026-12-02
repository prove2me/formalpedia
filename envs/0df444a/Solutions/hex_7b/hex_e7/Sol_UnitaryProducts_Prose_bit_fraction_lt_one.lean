-- Prove2me | solution 1 for UnitaryProducts.Prose.bit_fraction_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:10.561144+00:00
-- url     : https://prove2.me/submissions/fce48e69-d512-464d-a4db-ab4a4bbcccc2

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps

set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution (k : ℕ) (x : ℝ) :
    (2 : ℝ) ^ k * |x| - (⌊(2 : ℝ) ^ k * |x|⌋ : ℝ) < 1 := by
  linarith [Int.lt_floor_add_one ((2 : ℝ) ^ k * |x|)]
end UnitaryProducts.Prose
