-- Prove2me | solution 1 for Annulus.J_J
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:24.456203+00:00
-- url     : https://prove2.me/submissions/b0af74ed-bc19-423c-aa89-adaea5ee5468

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
theorem _root_.solution (x : Plane) : J (J x) = -x := by
  apply ext_coord <;> simp
end Annulus
