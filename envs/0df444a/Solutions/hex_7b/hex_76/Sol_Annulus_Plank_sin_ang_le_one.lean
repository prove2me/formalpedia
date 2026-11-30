-- Prove2me | solution 1 for Annulus.Plank.sin_ang_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:49.539063+00:00
-- url     : https://prove2.me/submissions/29fd35f6-579e-461a-919e-ea75c0498af9

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : |inner ℝ (J P.n) Q.n| ≤ 1 := by
  have := abs_real_inner_le_norm (J P.n) Q.n
  rwa [norm_J, P.norm_n, Q.norm_n, mul_one] at this
end Annulus.Plank
