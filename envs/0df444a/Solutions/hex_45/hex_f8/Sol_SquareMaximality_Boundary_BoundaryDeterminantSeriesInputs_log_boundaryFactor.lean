-- Prove2me | solution 1 for SquareMaximality.Boundary.BoundaryDeterminantSeriesInputs.log_boundaryFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:49:26.000699+00:00
-- url     : https://prove2.me/submissions/427795ba-ed83-486d-b371-95653ec2b5d7

import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_0d.hex_5a.Thm_SquareMaximality_Boundary_card_markedFaces_encodedBoundaryVacancies
import Theorems.hex_5d.hex_e1.Thm_SquareMaximality_Boundary_closedPlacementCount_encodedBoundaryVacancies_le
import Theorems.hex_ea.hex_4e.Thm_SquareMaximality_Boundary_closedPlacementCount_odd
import Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
import Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
import Theorems.hex_93.hex_27.Thm_SquareMaximality_Boundary_hasSum_horizontalSpanEven
import Theorems.hex_c0.hex_0d.Thm_SquareMaximality_Boundary_hasSum_verticalSpanEven
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_77.hex_46.Thm_SquareMaximality_Boundary_mem_interiorComponent
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Boundary_mem_walkMeetingStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_21.hex_05.Thm_SquareMaximality_Boundary_ofNatPoint_injective
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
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
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.closedPlacementCount_odd
attribute [local simp] SquareMaximality.Boundary.det_fourIminusAdjacency_empty
attribute [local simp] SquareMaximality.Boundary.faceGraph_adj_iff
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_interiorComponent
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
open ClosedWalk
namespace BoundaryDeterminantSeriesInputs
variable {κ : ℝ} {R S : ℕ} {A : Finset Point}
private theorem denominator_pos (a : ℕ) :
    0 < ((2 * (a + 1) : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (a + 1)) := by
  positivity
private theorem placementTerm_nonneg (a : ℕ) :
    0 ≤ evenPlacementTerm R S
      (boundaryVacancies R S (encodedVacancies R S A)) a := by
  unfold evenPlacementTerm
  positivity
private theorem placementTerm_le (a : ℕ) :
    evenPlacementTerm R S
        (boundaryVacancies R S (encodedVacancies R S A)) a ≤
      (boundaryVacancies R S (encodedVacancies R S A)).card *
          evenClosedWordTerm a +
        horizontalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A)) *
          evenHorizontalSpanTerm a +
        verticalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A)) *
          evenVerticalSpanTerm a := by
  let V := boundaryVacancies R S (encodedVacancies R S A)
  have hnat := closedPlacementCount_encodedBoundaryVacancies_le
    R S A (2 * (a + 1))
  have hreal : (closedPlacementCount R S V (2 * (a + 1)) : ℝ) ≤
      (V.card * closedWordCount (2 * (a + 1)) +
        horizontalInternalRunCount R S V *
          (∑ omega ∈ closedWords (2 * (a + 1)), (spanX omega + 1)) +
        verticalInternalRunCount R S V *
          (∑ omega ∈ closedWords (2 * (a + 1)), (spanY omega + 1)) : ℕ) := by
    exact_mod_cast hnat
  have hdiv := div_le_div_of_nonneg_right hreal (denominator_pos a).le
  dsimp only [V] at hdiv
  unfold evenPlacementTerm evenClosedWordTerm evenHorizontalSpanTerm
    evenVerticalSpanTerm
  push_cast at hdiv ⊢
  calc
    (closedPlacementCount R S
        (boundaryVacancies R S (encodedVacancies R S A)) (2 * (a + 1)) : ℝ) /
        ((2 : ℝ) * (a + 1) * 4 ^ (2 * (a + 1))) ≤ _ := hdiv
    _ = _ := by
      field_simp [ne_of_gt (denominator_pos a)]
private theorem spanLog_le_logFour :
    Real.log (4 / (1 + Real.sqrt 2)) ≤ Real.log 4 := by
  have hden : 0 < 1 + Real.sqrt 2 := by positivity
  have hratioPos : 0 < (4 : ℝ) / (1 + Real.sqrt 2) := div_pos (by norm_num) hden
  apply Real.log_le_log hratioPos
  rw [div_le_iff₀ hden]
  nlinarith [Real.sqrt_nonneg 2]
end BoundaryDeterminantSeriesInputs
end Boundary
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
open SquareMaximality.Boundary.BoundaryDeterminantSeriesInputs
variable {κ : ℝ} {R S : ℕ} {A : Finset Point}
namespace SquareMaximality.Boundary.BoundaryDeterminantSeriesInputs
theorem _root_.solution
    (d : BoundaryDeterminantSeriesInputs κ R S A)
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected) :
    Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
        canonicalBoundary R S A) : ℝ) -
      Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
        -κ * (canonicalBoundary R S A).card := by
  let V := boundaryVacancies R S (encodedVacancies R S A)
  let gx := horizontalInternalRunCount R S V
  let gy := verticalInternalRunCount R S V
  let L := Real.log (4 / (1 + Real.sqrt 2))
  let majorant : ℕ → ℝ := fun a =>
    V.card * evenClosedWordTerm a + gx * evenHorizontalSpanTerm a +
      gy * evenVerticalSpanTerm a
  have hx : HasSum evenHorizontalSpanTerm L := by
    refine HasSum.congr_fun hasSum_horizontalSpanEven ?_
    intro a
    rfl
  have hy : HasSum evenVerticalSpanTerm L := by
    refine HasSum.congr_fun hasSum_verticalSpanEven ?_
    intro a
    rfl
  have hmajorant : HasSum majorant
      (V.card * (Real.log 4 - κ) + gx * L + gy * L) := by
    have hclosed : HasSum (fun a =>
        (V.card : ℝ) * evenClosedWordTerm a)
        ((V.card : ℝ) * (Real.log 4 - κ)) :=
      HasSum.mul_left (V.card : ℝ) d.walkEntropy
    have hhoriz : HasSum (fun a =>
        (gx : ℝ) * evenHorizontalSpanTerm a) ((gx : ℝ) * L) :=
      HasSum.mul_left (gx : ℝ) hx
    have hvert : HasSum (fun a =>
        (gy : ℝ) * evenVerticalSpanTerm a) ((gy : ℝ) * L) :=
      HasSum.mul_left (gy : ℝ) hy
    exact HasSum.congr_fun ((hclosed.add hhoriz).add hvert) (fun _ => rfl)
  have hplacementSummable : Summable (fun a =>
      evenPlacementTerm R S V a) := by
    apply Summable.of_nonneg_of_le
    · intro a
      exact placementTerm_nonneg a
    · intro a
      exact placementTerm_le a
    · exact hmajorant.summable
  have hseries : (∑' a : ℕ, evenPlacementTerm R S V a) ≤
      V.card * (Real.log 4 - κ) + gx * L + gy * L := by
    calc
      (∑' a : ℕ, evenPlacementTerm R S V a) ≤ ∑' a : ℕ, majorant a :=
        hplacementSummable.tsum_le_tsum (fun a => placementTerm_le a)
          hmajorant.summable
      _ = V.card * (Real.log 4 - κ) + gx * L + gy * L :=
        hmajorant.tsum_eq
  have hfaces := card_markedFaces_encodedBoundaryVacancies
    hHull hconn
  have hVcard : V.card = (canonicalBoundary R S A).card := by
    dsimp only [V, canonicalBoundary, canonicalVacancies]
    exact (Finset.card_image_of_injective _ ofNatPoint_injective).symm
  have hmargin : 0 ≤ Real.log 4 - L := sub_nonneg.mpr spanLog_le_logFour
  have hgxy :
      0 ≤ ((gx : ℝ) + (gy : ℝ)) * (Real.log 4 - L) :=
    mul_nonneg (by positivity) hmargin
  have hbase : κ * (V.card : ℝ) ≤
      ((V.card : ℝ) + (gx : ℝ) + (gy : ℝ)) * Real.log 4 -
        ((V.card : ℝ) * (Real.log 4 - κ) +
          (gx : ℝ) * L + (gy : ℝ) * L) := by
    calc
      κ * (V.card : ℝ) ≤
          κ * (V.card : ℝ) +
            ((gx : ℝ) + (gy : ℝ)) * (Real.log 4 - L) :=
        le_add_of_nonneg_right hgxy
      _ = ((V.card : ℝ) + (gx : ℝ) + (gy : ℝ)) * Real.log 4 -
          ((V.card : ℝ) * (Real.log 4 - κ) +
            (gx : ℝ) * L + (gy : ℝ) * L) := by ring
  have hlower : κ * (canonicalBoundary R S A).card ≤
      Real.log (tauRect (R + 1) (S + 1) : ℝ) -
        Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          canonicalBoundary R S A) : ℝ) := by
    rw [d.logRatio]
    have hfaces' :
        ((markedFaces R S V).card : ℝ) = (V.card : ℝ) + gx + gy := by
      exact_mod_cast hfaces
    rw [show boundaryVacancies R S (encodedVacancies R S A) = V from rfl]
    rw [hfaces']
    rw [← hVcard]
    exact hbase.trans (sub_le_sub_left hseries _)
  linarith
end SquareMaximality.Boundary.BoundaryDeterminantSeriesInputs
