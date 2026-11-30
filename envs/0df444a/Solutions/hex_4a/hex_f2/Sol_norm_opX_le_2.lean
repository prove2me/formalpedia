-- Prove2me | solution 2 for norm_opX_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:14:46.851795+00:00
-- url     : https://prove2.me/submissions/5af4eeee-caa0-4f77-85a9-26365acbb7a4

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_c2.hex_4d.Thm_norm_shift_le
public import Theorems.hex_4c.hex_6d.Thm_norm_shiftAdj_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (k : ℝ) : ‖opX k‖ ≤ |k| := by
  unfold opX
  have h1 : ‖-(I * (k : ℂ) / 2)‖ = |k| / 2 := by
    simp [norm_neg, Complex.norm_I]
  rw [norm_smul, h1]
  calc |k| / 2 * ‖shift + shiftAdj‖ ≤ |k| / 2 * 2 := by
        gcongr
        exact (norm_add_le _ _).trans (by linarith [norm_shift_le, norm_shiftAdj_le])
    _ = |k| := by ring
