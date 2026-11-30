-- Prove2me | solution 1 for Annulus.Plank.ang_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:28.702974+00:00
-- url     : https://prove2.me/submissions/a1066fff-79ec-4fcd-ad10-f17800dce23f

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
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : P.ang Q ≤ π / 2 := by
  rw [ang, Real.arccos_le_pi_div_two]; exact abs_nonneg _
end Annulus.Plank
