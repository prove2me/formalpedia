-- Prove2me | solution 1 for UnitaryProducts.Prose.chord_change_variable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:29.300774+00:00
-- url     : https://prove2.me/submissions/e34be6d4-4115-4392-a0f5-57ccdd5f0f71

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (f : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, f (2 * u - 1)) =
      (1 / 2 : ℝ) * ∫ v in (-1 : ℝ)..1, f v := by
  have h := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    f (by norm_num : (2 : ℝ) ≠ 0) (-1)
  simpa only [mul_zero, zero_add, mul_one, show (2 : ℝ) + -1 = 1 by norm_num,
    sub_eq_add_neg, smul_eq_mul, one_div] using h
end UnitaryProducts.Prose
