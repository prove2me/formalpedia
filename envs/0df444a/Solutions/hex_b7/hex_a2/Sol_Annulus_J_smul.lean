-- Prove2me | solution 1 for Annulus.J_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:26.673436+00:00
-- url     : https://prove2.me/submissions/daa47b2f-cad4-44c0-984e-4f8d47d1d473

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
theorem _root_.solution (a : ℝ) (x : Plane) : J (a • x) = a • J x := by
  apply ext_coord <;> simp
end Annulus
