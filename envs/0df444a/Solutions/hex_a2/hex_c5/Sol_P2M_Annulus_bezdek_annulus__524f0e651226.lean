-- Prove2me | solution 1 for P2M_Annulus_bezdek_annulus__524f0e651226
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:17.5638+00:00
-- url     : https://prove2.me/submissions/ff94fcef-0e05-4f5d-a9a0-d77dbc7c956f

module
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
public import Theorems.hex_94.hex_61.Thm_Annulus_overlap_theorem
public import Theorems.hex_47.hex_79.Thm_Annulus_bezdek_annulus_of_overlap


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution :
    ∃ rStar > 0, ∀ F : Finset Plank,
      unitDisk \ closedBall 0 rStar ⊆ ⋃ P ∈ F, P.carrier → 2 ≤ ∑ P ∈ F, P.width := by
  obtain ⟨c, hc, h⟩ := overlap_theorem
  exact bezdek_annulus_of_overlap hc h
end Annulus
