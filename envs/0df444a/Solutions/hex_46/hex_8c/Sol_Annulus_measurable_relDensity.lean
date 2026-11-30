-- Prove2me | solution 1 for Annulus.measurable_relDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:18.155881+00:00
-- url     : https://prove2.me/submissions/5a4d48d5-9b47-4f52-a812-4f70b6c1c540

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution : Measurable relDensity := by
  unfold relDensity
  fun_prop
end Annulus
