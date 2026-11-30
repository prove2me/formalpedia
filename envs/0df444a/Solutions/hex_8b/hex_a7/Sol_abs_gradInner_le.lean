-- Prove2me | solution 1 for abs_gradInner_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:13.73923+00:00
-- url     : https://prove2.me/submissions/468fd124-40fc-4db2-8737-c45864df7f19

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution (L M : ℂ →L[ℝ] ℝ) : |gradInner L M| ≤ 2 * (‖L‖ * ‖M‖) := by
  unfold gradInner
  have h1 : |L 1| ≤ ‖L‖ := by simpa using L.le_opNorm 1
  have h2 : |M 1| ≤ ‖M‖ := by simpa using M.le_opNorm 1
  have h3 : |L Complex.I| ≤ ‖L‖ := by simpa using L.le_opNorm Complex.I
  have h4 : |M Complex.I| ≤ ‖M‖ := by simpa using M.le_opNorm Complex.I
  calc |L 1 * M 1 + L Complex.I * M Complex.I| ≤ |L 1| * |M 1| + |L Complex.I| * |M Complex.I| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖L‖ * ‖M‖ + ‖L‖ * ‖M‖ := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring
