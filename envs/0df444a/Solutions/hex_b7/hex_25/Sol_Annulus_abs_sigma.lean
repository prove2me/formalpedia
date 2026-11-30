-- Prove2me | solution 1 for Annulus.abs_sigma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:14.572308+00:00
-- url     : https://prove2.me/submissions/715bf247-6ddb-46b4-a899-22d6b37d9685

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num
end Annulus
