-- Prove2me | solution 1 for Annulus.abs_inner_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:56.081232+00:00
-- url     : https://prove2.me/submissions/757e59de-dff1-42a2-9ea1-79681fb8a9f7

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : |inner ℝ a b| ≤ 1 := by
  have := abs_real_inner_le_norm a b; rwa [ha, hb, mul_one] at this
end Annulus
