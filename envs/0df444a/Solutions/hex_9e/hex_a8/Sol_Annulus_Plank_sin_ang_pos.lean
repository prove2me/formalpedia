-- Prove2me | solution 1 for Annulus.Plank.sin_ang_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:14.593268+00:00
-- url     : https://prove2.me/submissions/9ce31bb7-dd3e-4c72-b193-12ae44e7f25c

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_e1.hex_99.Thm_Annulus_Plank_ang_ne_zero_iff

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution {P Q : Plank} (h : P.ang Q ≠ 0) : 0 < |inner ℝ (J P.n) Q.n| :=
  abs_pos.2 ((P.ang_ne_zero_iff Q).1 h)
end Annulus.Plank
