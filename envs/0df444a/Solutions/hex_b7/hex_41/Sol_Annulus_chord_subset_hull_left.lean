-- Prove2me | solution 1 for Annulus.chord_subset_hull_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:52.091109+00:00
-- url     : https://prove2.me/submissions/94fa0f2a-5974-486a-87b1-195a796d084e

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (P Q : Plank) : chord P ⊆ hull P Q :=
  subset_union_left.trans (subset_convexHull ℝ _)
end Annulus
