-- Prove2me | solution 2 for Annulus.measurable_relDensity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:05:50.664086+00:00
-- url     : https://prove2.me/submissions/478965c6-9a8f-49a9-9699-0ec17072eb55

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
theorem solution : Measurable relDensity := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold relDensity; first | fun_prop | continuity | measurability | simp_all | aesop)
