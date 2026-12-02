-- Prove2me | solution 1 for SquareMaximality.Boundary.occupiedLineEdges_add_vacancies_add_internalRuns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:35.836809+00:00
-- url     : https://prove2.me/submissions/3848fd6d-ab8b-4795-b0b0-dcabdefd9c12

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
import Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_2e.hex_3b.Thm_SquareMaximality_Windows_rightBoundaryRun_subset
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.det_fourIminusAdjacency_empty
attribute [local simp] SquareMaximality.Boundary.faceGraph_adj_iff
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


section
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
open Multigraph
private theorem card_positiveComplementRunStarts_eq_fall
    (L : ℕ) (B : Finset ℕ) :
    (positiveComplementRunStarts L B).card = (fallTransitions L B).card := by
  classical
  apply Finset.card_bij (fun x _ => x - 1)
  · intro x hx
    have hxRun : x ∈ runStarts L (line L \ B) :=
      (Finset.mem_erase.mp hx).2
    have hxne : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hs := mem_runStarts.mp hxRun
    simp only [fallTransitions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, ?_⟩
    · by_contra hpredB
      have hpredLine : x - 1 ∈ line L := mem_line.mpr (by omega)
      exact hs.2.2.resolve_left hxne
        (Finset.mem_sdiff.mpr ⟨hpredLine, hpredB⟩)
    · have hxComp := Finset.mem_sdiff.mp hs.2.1
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ x)] using hxComp.2
  · intro x₁ hx₁ x₂ hx₂ h
    have hx₁ne : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
    have hx₂ne : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
    omega
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    have htlt : t < L := Finset.mem_range.mp ht'.1
    refine ⟨t + 1, ?_, by omega⟩
    change t + 1 ∈ (runStarts L (line L \ B)).erase 0
    rw [Finset.mem_erase]
    refine ⟨by omega, mem_runStarts.mpr ?_⟩
    refine ⟨by omega, Finset.mem_sdiff.mpr ⟨mem_line.mpr (by omega), ht'.2.2⟩,
      Or.inr ?_⟩
    intro hcomp
    have htComp : t ∈ line L \ B := by simpa using hcomp
    exact (Finset.mem_sdiff.mp htComp).2 ht'.2.1
private theorem card_runStarts_complement_eq_fall_add_boundary
    (L : ℕ) (B : Finset ℕ) :
    (runStarts L (line L \ B)).card =
      (fallTransitions L B).card + if 0 ∈ B then 0 else 1 := by
  classical
  have hpositive := card_positiveComplementRunStarts_eq_fall L B
  by_cases h0 : 0 ∈ B
  · have h0not : 0 ∉ runStarts L (line L \ B) := by
      intro h
      exact (Finset.mem_sdiff.mp (mem_runStarts.mp h).2.1).2 h0
    simp [positiveComplementRunStarts, h0, h0not] at hpositive ⊢
    exact hpositive
  · have h0Run : 0 ∈ runStarts L (line L \ B) := by
      apply mem_runStarts.mpr
      exact ⟨by omega, Finset.mem_sdiff.mpr ⟨mem_line.mpr (by omega), h0⟩, Or.inl rfl⟩
    have herase := Finset.card_erase_add_one h0Run
    simp only [positiveComplementRunStarts] at hpositive
    simp [h0]
    omega
private theorem card_internalRunStarts_eq_nonterminalRise
    (L : ℕ) (B : Finset ℕ) :
    (internalRunStarts L B).card = (nonterminalRiseTransitions L B).card := by
  classical
  apply Finset.card_bij (fun a _ => a - 1)
  · intro a ha
    have hi := mem_internalRunStarts.mp ha
    simp only [nonterminalRiseTransitions, Finset.mem_filter, riseTransitions,
      Finset.mem_range]
    refine ⟨⟨by omega, hi.2.2.2.1, ?_⟩, ?_⟩
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ a)] using hi.2.2.1
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ a)] using hi.2.2.2.2
  · intro a₁ ha₁ a₂ ha₂ h
    have h₁ := (mem_internalRunStarts.mp ha₁).2.1
    have h₂ := (mem_internalRunStarts.mp ha₂).2.1
    omega
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    have hrise := Finset.mem_filter.mp ht'.1
    have htlt : t < L := Finset.mem_range.mp hrise.1
    refine ⟨t + 1, ?_, by omega⟩
    apply mem_internalRunStarts.mpr
    exact ⟨by omega, by omega, hrise.2.2, by simpa using hrise.2.1, ht'.2⟩
private theorem rise_eq_nonterminal_union_terminal (L : ℕ) (B : Finset ℕ) :
    riseTransitions L B =
      nonterminalRiseTransitions L B ∪ terminalRiseTransitions L B := by
  classical
  ext x
  simp only [nonterminalRiseTransitions, terminalRiseTransitions,
    Finset.mem_union, Finset.mem_filter]
  tauto
private theorem nonterminalRise_disjoint_terminal (L : ℕ) (B : Finset ℕ) :
    Disjoint (nonterminalRiseTransitions L B) (terminalRiseTransitions L B) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
private theorem terminalRiseTransitions_eq_empty_of_not_mem
    {L : ℕ} {B : Finset ℕ} (hL : L ∉ B) :
    terminalRiseTransitions L B = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have hright := (Finset.mem_filter.mp hx).2
    have hrightMem := mem_rightBoundaryRun.mp hright
    exact (hL (hrightMem.2 (by simp [hrightMem.1]))).elim
  · intro hx
    simp at hx
private theorem terminalRiseTransitions_card_eq_one_of_mem_of_ne_line
    {L : ℕ} {B : Finset ℕ} (hB : B ⊆ line L)
    (hL : L ∈ B) (hne : B ≠ line L) :
    (terminalRiseTransitions L B).card = 1 := by
  classical
  have hrightNonempty : (rightBoundaryRun L B).Nonempty := by
    refine ⟨L, mem_rightBoundaryRun.mpr ⟨le_rfl, ?_⟩⟩
    simpa using hL
  let a := (rightBoundaryRun L B).min' hrightNonempty
  have haRight : a ∈ rightBoundaryRun L B :=
    (rightBoundaryRun L B).min'_mem hrightNonempty
  have haBounds := mem_rightBoundaryRun.mp haRight
  have haPos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    apply hne
    apply Finset.Subset.antisymm hB
    intro x hx
    have hxL := mem_line.mp hx
    exact haBounds.2 (by simpa [ha0] using hx)
  have hpredNot : a - 1 ∉ B := by
    intro hpred
    have hpredRight : a - 1 ∈ rightBoundaryRun L B := by
      apply mem_rightBoundaryRun.mpr
      refine ⟨by omega, ?_⟩
      intro z hz
      simp only [Finset.mem_Icc] at hz
      by_cases hzpred : z = a - 1
      · simpa [hzpred] using hpred
      · exact haBounds.2 (by
          simp only [Finset.mem_Icc]
          omega)
    have hmin := (rightBoundaryRun L B).min'_le (a - 1) hpredRight
    omega
  have hterminal : a - 1 ∈ terminalRiseTransitions L B := by
    simp only [terminalRiseTransitions, Finset.mem_filter, riseTransitions,
      Finset.mem_range]
    refine ⟨⟨by omega, hpredNot, ?_⟩, ?_⟩
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ a)] using
        rightBoundaryRun_subset L B haRight
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ a)] using haRight
  apply Finset.card_eq_one.mpr
  refine ⟨a - 1, ?_⟩
  ext x
  constructor
  · intro hx
    simp only [Finset.mem_singleton]
    have hx' := Finset.mem_filter.mp hx
    have hrise := Finset.mem_filter.mp hx'.1
    have hxRight := mem_rightBoundaryRun.mp hx'.2
    have hax : a ≤ x + 1 :=
      (rightBoundaryRun L B).min'_le (x + 1) hx'.2
    have hxa : x + 1 ≤ a := by
      by_contra h
      have ha_le_x : a ≤ x := by omega
      exact hrise.2.1 (haBounds.2 (by
        simp only [Finset.mem_Icc]
        exact ⟨ha_le_x, by omega⟩))
    omega
  · intro hx
    have hxEq : x = a - 1 := Finset.mem_singleton.mp hx
    simpa [hxEq] using hterminal
private theorem card_rise_eq_internal_add_boundary
    (L : ℕ) (B : Finset ℕ) (hB : B ⊆ line L) (hne : B ≠ line L) :
    (riseTransitions L B).card =
      (internalRunStarts L B).card + if L ∈ B then 1 else 0 := by
  classical
  rw [rise_eq_nonterminal_union_terminal,
    Finset.card_union_of_disjoint (nonterminalRise_disjoint_terminal L B),
    ← card_internalRunStarts_eq_nonterminalRise]
  by_cases hL : L ∈ B
  · rw [if_pos hL, terminalRiseTransitions_card_eq_one_of_mem_of_ne_line hB hL hne]
  · rw [if_neg hL, terminalRiseTransitions_eq_empty_of_not_mem hL]
    simp
private theorem rise_sub_fall_eq_endpoints (L : ℕ) (B : Finset ℕ) :
    ((riseTransitions L B).card : ℤ) - (fallTransitions L B).card =
      (if L ∈ B then 1 else 0) - (if 0 ∈ B then 1 else 0) := by
  classical
  let b : ℕ → ℤ := fun x => if x ∈ B then 1 else 0
  have hrise : ((riseTransitions L B).card : ℤ) =
      ∑ x ∈ Finset.range L, if x ∉ B ∧ x + 1 ∈ B then 1 else 0 := by
    simp [riseTransitions]
  have hfall : ((fallTransitions L B).card : ℤ) =
      ∑ x ∈ Finset.range L, if x ∈ B ∧ x + 1 ∉ B then 1 else 0 := by
    simp [fallTransitions]
  rw [hrise, hfall, ← Finset.sum_sub_distrib]
  calc
    (∑ x ∈ Finset.range L, ((if x ∉ B ∧ x + 1 ∈ B then (1 : ℤ) else 0) -
          (if x ∈ B ∧ x + 1 ∉ B then (1 : ℤ) else 0))) =
        ∑ x ∈ Finset.range L, (b (x + 1) - b x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [b]
      by_cases hx : x ∈ B <;> by_cases hx1 : x + 1 ∈ B <;> simp [hx, hx1]
    _ = b L - b 0 := Finset.sum_range_sub b L
    _ = (if L ∈ B then 1 else 0) - (if 0 ∈ B then 1 else 0) := rfl
private theorem card_complement_runStarts_eq_internal_add_one
    (L : ℕ) (B : Finset ℕ) (hB : B ⊆ line L) (hne : B ≠ line L) :
    (runStarts L (line L \ B)).card = (internalRunStarts L B).card + 1 := by
  classical
  have hrun := card_runStarts_complement_eq_fall_add_boundary L B
  have hrise := card_rise_eq_internal_add_boundary L B hB hne
  have hbalance := rise_sub_fall_eq_endpoints L B
  by_cases h0 : 0 ∈ B <;> by_cases hL : L ∈ B <;>
    simp [h0, hL] at hrun hrise hbalance ⊢ <;> omega
private theorem card_occupiedLineEdgeStarts_eq_predecessorOccupied
    (L : ℕ) (B : Finset ℕ) :
    (occupiedLineEdgeStarts L B).card = (predecessorOccupied L B).card := by
  classical
  apply Finset.card_bij (fun x _ => x + 1)
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxlt : x < L := Finset.mem_range.mp hx'.1
    simp only [predecessorOccupied, Finset.mem_filter, Finset.mem_sdiff, mem_line]
    exact ⟨⟨by omega, hx'.2.2⟩, by omega, by simpa using hx'.2.1⟩
  · intro x₁ hx₁ x₂ hx₂ h
    omega
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hyComp := Finset.mem_sdiff.mp hy'.1
    have hyL := mem_line.mp hyComp.1
    refine ⟨y - 1, ?_, by omega⟩
    simp only [occupiedLineEdgeStarts, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hy'.2.2, ?_⟩
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ y)] using hyComp.2
private theorem runStarts_union_predecessorOccupied
    (L : ℕ) (B : Finset ℕ) :
    runStarts L (line L \ B) ∪ predecessorOccupied L B = line L \ B := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hrun | hpred
    · exact (mem_runStarts.mp hrun).2.1
    · exact (Finset.mem_filter.mp hpred).1
  · intro hx
    have hx' := Finset.mem_sdiff.mp hx
    by_cases hzero : x = 0
    · apply Finset.mem_union.mpr
      exact Or.inl (mem_runStarts.mpr ⟨mem_line.mp hx'.1, hx, Or.inl hzero⟩)
    · by_cases hpredB : x - 1 ∈ B
      · apply Finset.mem_union.mpr
        exact Or.inl (mem_runStarts.mpr ⟨mem_line.mp hx'.1, hx, Or.inr (by
          intro hcomp
          exact (Finset.mem_sdiff.mp hcomp).2 hpredB)⟩)
      · apply Finset.mem_union.mpr
        exact Or.inr (Finset.mem_filter.mpr ⟨hx, by omega, hpredB⟩)
private theorem runStarts_disjoint_predecessorOccupied (L : ℕ) (B : Finset ℕ) :
    Disjoint (runStarts L (line L \ B)) (predecessorOccupied L B) := by
  classical
  rw [Finset.disjoint_left]
  intro x hrun hpred
  have hs := mem_runStarts.mp hrun
  have hp := Finset.mem_filter.mp hpred
  rcases hs.2.2 with hzero | hnot
  · omega
  · exact hnot (Finset.mem_sdiff.mpr ⟨mem_line.mpr (by omega), hp.2.2⟩)
end Boundary
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open Multigraph
namespace SquareMaximality.Boundary
theorem _root_.solution
    (L : ℕ) (B : Finset ℕ) (hB : B ⊆ line L) (hne : B ≠ line L) :
    (occupiedLineEdgeStarts L B).card + B.card +
        (internalRunStarts L B).card = L := by
  have hcompCard : (line L \ B).card + B.card = L + 1 := by
    rw [Finset.card_sdiff_add_card_eq_card hB]
    simp [line]
  have hpartition :
      (runStarts L (line L \ B)).card + (predecessorOccupied L B).card =
        (line L \ B).card := by
    rw [← Finset.card_union_of_disjoint
      (runStarts_disjoint_predecessorOccupied L B),
      runStarts_union_predecessorOccupied]
  rw [← card_occupiedLineEdgeStarts_eq_predecessorOccupied,
    card_complement_runStarts_eq_internal_add_one L B hB hne] at hpartition
  omega
end SquareMaximality.Boundary
