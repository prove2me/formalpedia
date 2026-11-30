-- Prove2me | solution 1 for Annulus.unit_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:30.922671+00:00
-- url     : https://prove2.me/submissions/4df5eacd-10f5-4f0e-98d7-eafa95a60f4b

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
theorem _root_.solution {a : Plane} (ha : ‖a‖ = 1) : a 0 ^ 2 + a 1 ^ 2 = 1 := by
  have := norm_sq_eq_coord a; rw [ha] at this; linarith
end Annulus
