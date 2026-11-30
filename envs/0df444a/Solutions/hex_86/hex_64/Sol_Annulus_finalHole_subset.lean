-- Prove2me | solution 1 for Annulus.finalHole_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:17.08947+00:00
-- url     : https://prove2.me/submissions/2d3564a4-d18d-4386-8d61-977486d31daa

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
open Classical
namespace Annulus
theorem _root_.solution (P : ι → Plank) (pairs : Finset (ι × ι)) :
    finalHole P pairs ⊆ holeF P ∪ ⋃ k ∈ removedSet pairs, ((P k).carrier ∩ unitDisk) := by
  intro x hx
  simp only [finalHole, mem_diff, mem_iUnion, not_exists] at hx
  by_cases h : ∃ k, x ∈ (P k).carrier
  · obtain ⟨k, hk⟩ := h
    right
    have hkr : k ∈ removedSet pairs := by
      by_contra hc; exact hx.2 k hc hk
    simp only [mem_iUnion]
    exact ⟨k, hkr, hk, ball_subset_closedBall hx.1⟩
  · left
    push_neg at h
    exact ⟨ball_subset_closedBall hx.1, by simpa using h⟩
end Annulus
