-- Prove2me | solution 1 for ShiftExample.one_le_norm_inputPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:04.070392+00:00
-- url     : https://prove2.me/submissions/d0dccb77-6019-4fbb-921e-7e1296d2fbde

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
public import Theorems.hex_6a.hex_4e.Thm_ShiftExample_inputPhi_testInput
public import Theorems.hex_17.hex_4c.Thm_ShiftExample_norm_testInput
public import Theorems.hex_e1.hex_fd.Thm_ShiftExample_norm_testOutput

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}
namespace ShiftExample
theorem _root_.solution (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) : 1 ≤ ‖inputPhi p t‖ := by
  -- `‖Φ t u_t‖ = ‖u_t‖ > 0` for the test input `u_t`
  have h1 : ‖inputPhi p t (testInput p t)‖ ≤ ‖inputPhi p t‖ * ‖testInput p t‖ :=
    (inputPhi p t).le_opNorm (testInput p t)
  rw [inputPhi_testInput, norm_testOutput hp ht.le, ← norm_testInput hp ht.le] at h1
  have hpos : 0 < ‖testInput p t‖ := by
    rw [norm_testInput hp ht.le]
    exact Real.rpow_pos_of_pos ht _
  by_contra h
  have h2 : ‖inputPhi p t‖ * ‖testInput p t‖ < 1 * ‖testInput p t‖ :=
    mul_lt_mul_of_pos_right (not_le.1 h) hpos
  linarith
end ShiftExample
