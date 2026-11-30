-- Prove2me | solution 1 for Annulus.Plank.ang_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:49.187437+00:00
-- url     : https://prove2.me/submissions/dfcdc0da-66c9-4775-900b-d55640ff0dcc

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
theorem _root_.solution (P Q : Plank) : P.ang Q = Q.ang P := by
  rw [ang, ang, real_inner_comm]
end Annulus.Plank
