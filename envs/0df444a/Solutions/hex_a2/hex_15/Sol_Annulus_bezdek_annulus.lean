-- Prove2me | solution 1 for Annulus.bezdek_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:43.62621+00:00
-- url     : https://prove2.me/submissions/935ad86e-2b67-418b-ba31-494f0372d30f

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_47.hex_79.Thm_Annulus_bezdek_annulus_of_overlap

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (hov : OverlapTheoremWith cOv) :
    ∃ rStar > 0, ∀ F : Finset Plank,
      unitDisk \ closedBall 0 rStar ⊆ ⋃ P ∈ F, P.carrier → 2 ≤ ∑ P ∈ F, P.width :=
  bezdek_annulus_of_overlap (by norm_num [cOv]) hov
end Annulus
