-- Prove2me | solution 1 for SquareMaximality.Boundary.closedPlacementCount_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:33.811554+00:00
-- url     : https://prove2.me/submissions/2be7b1dd-5a3f-4035-a10a-a33bb521464e

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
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
import Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Boundary_mem_walkMeetingStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_7d.hex_36.Thm_SquareMaximality_Boundary_walk_charging
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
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
attribute [local simp] SquareMaximality.Boundary.mem_walkMeetingStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply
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
open ClosedWalk
private theorem sum_charge {α : Type*} (s : Finset α)
    (a b c : ℕ) (f g : α → ℕ) :
    (∑ x ∈ s, (a + f x * b + g x * c)) =
      a * s.card + b * (∑ x ∈ s, f x) + c * (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      rw [ih]
      ring
end Boundary
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ)
    (hV : V ⊆ grid R S)
    (hinj : ∀ ω ∈ closedWords n,
      SlidingWindowInjection R S (spanX ω + 1) V) :
    closedPlacementCount R S V n ≤
      V.card * closedWordCount n +
        horizontalInternalRunCount R S V *
          (∑ ω ∈ closedWords n, (spanX ω + 1)) +
        verticalInternalRunCount R S V *
          (∑ ω ∈ closedWords n, (spanY ω + 1)) := by
  classical
  rw [closedPlacementCount]
  calc
    (∑ ω ∈ closedWords n, (walkMeetingStarts R S V ω).card) ≤
        ∑ ω ∈ closedWords n,
          (V.card + (spanX ω + 1) * horizontalInternalRunCount R S V +
            (spanY ω + 1) * verticalInternalRunCount R S V) := by
      apply Finset.sum_le_sum
      intro ω hω
      exact walk_charging R S V ω hV (hinj ω hω)
    _ = V.card * closedWordCount n +
        horizontalInternalRunCount R S V *
          (∑ ω ∈ closedWords n, (spanX ω + 1)) +
        verticalInternalRunCount R S V *
          (∑ ω ∈ closedWords n, (spanY ω + 1)) := by
      rw [sum_charge, closedWordCount]
end SquareMaximality.Boundary
