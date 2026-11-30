-- Prove2me | solution 1 for Annulus.sin_add_le_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:55.991994+00:00
-- url     : https://prove2.me/submissions/61bc80b7-88e5-4d91-aa0b-e5b8dda88e1c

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
theorem _root_.solution {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) (hy : 0 ≤ y) (hy' : y ≤ π / 2) :
    Real.sin (x + y) ≤ Real.sin x + Real.sin y := by
  rw [Real.sin_add]
  have h1 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have h2 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_pos])
  have h3 : Real.cos x ≤ 1 := Real.cos_le_one x
  have h4 : Real.cos y ≤ 1 := Real.cos_le_one y
  nlinarith
end Annulus
