-- Prove2me | solution 1 for Annulus.convex_chord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:41.4519+00:00
-- url     : https://prove2.me/submissions/921eac59-9d46-4b36-ba44-6b9bd0edc7a1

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
theorem _root_.solution (P : Plank) : Convex ℝ (chord P) := by
  refine Convex.inter ?_ (convex_closedBall _ _)
  intro x hx y hy a b ha hb hab
  simp only [Plank.centerLine, mem_setOf_eq] at hx hy ⊢
  rw [inner_add_left, inner_smul_left, inner_smul_left, hx, hy]
  simp only [RCLike.conj_to_real]
  rw [← add_mul, hab, one_mul]
end Annulus
