-- Prove2me | solution 1 for norm_opX_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:08:39.320702+00:00
-- url     : https://prove2.me/submissions/24b07ad0-3b2b-4ec3-9084-7891681c57f9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem solution (k : ℝ) : ‖opX k‖ ≤ |k| := by
  have hS : ‖shift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hA : ‖shiftAdj‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h2 : ‖shift + shiftAdj‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have h1 : ‖-(Complex.I * (k : ℂ) / 2)‖ = |k| / 2 := by simp
  unfold opX
  rw [norm_smul, h1]
  calc |k| / 2 * ‖shift + shiftAdj‖ ≤ |k| / 2 * 2 := by gcongr
    _ = |k| := by ring
