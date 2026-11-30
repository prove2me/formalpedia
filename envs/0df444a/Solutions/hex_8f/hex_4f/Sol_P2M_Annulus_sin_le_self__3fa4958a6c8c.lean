-- Prove2me | solution 1 for P2M_Annulus_sin_le_self__3fa4958a6c8c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:27.273731+00:00
-- url     : https://prove2.me/submissions/b3c5fcb2-5992-465b-82b3-d5a748958297

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := Real.sin_le hx
end Annulus
