-- Prove2me | solution 1 for Annulus.relWidthMeasure_ball_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:02.564045+00:00
-- url     : https://prove2.me/submissions/1ba394cf-4db7-4790-81cf-d83c6299e81f

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_9b.hex_44.Thm_Annulus_relDensity_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution : relWidthMeasure (ball (0 : Plane) 1)ᶜ = 0 := by
  rw [relWidthMeasure, withDensity_apply _ measurableSet_ball.compl]
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_ball.compl
    (fun x hx => relDensity_eq_zero (by simpa using hx))]
  simp
end Annulus
