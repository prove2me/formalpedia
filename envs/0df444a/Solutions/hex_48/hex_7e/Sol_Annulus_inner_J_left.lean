-- Prove2me | solution 1 for Annulus.inner_J_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:11.590807+00:00
-- url     : https://prove2.me/submissions/1a8dd695-478e-4ec9-9677-eb57c6165203

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (x y : Plane) : inner ℝ (J x) y = -inner ℝ x (J y) := by
  rw [inner_eq_coord, inner_eq_coord]; simp
end Annulus
