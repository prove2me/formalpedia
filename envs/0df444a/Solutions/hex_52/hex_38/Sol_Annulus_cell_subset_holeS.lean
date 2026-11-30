-- Prove2me | solution 1 for Annulus.cell_subset_holeS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:16.185928+00:00
-- url     : https://prove2.me/submissions/9155d488-d66a-4a76-9af3-467528dff66e

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (S A : Finset ι) : cell P S A ⊆ holeS P S := by
  intro y hy
  refine ⟨mem_ball_zero_iff.2 hy.1, ?_⟩
  simp only [mem_iUnion, not_exists]
  intro k hk hyk
  have hc := hyk
  simp only [Plank.carrier, mem_setOf_eq] at hc
  by_cases hkA : k ∈ A
  · have := (hy.2 k hk).1 hkA; linarith [hc.1]
  · have := (hy.2 k hk).2 hkA; linarith [hc.2]
end Annulus
