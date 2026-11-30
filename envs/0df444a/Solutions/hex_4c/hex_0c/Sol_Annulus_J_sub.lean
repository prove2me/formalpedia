-- Prove2me | solution 1 for Annulus.J_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:01.248513+00:00
-- url     : https://prove2.me/submissions/0b9c72a7-a37b-460e-b690-57229285c696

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
theorem _root_.solution (x y : Plane) : J (x - y) = J x - J y := by
  apply ext_coord <;> simp; ring
end Annulus
