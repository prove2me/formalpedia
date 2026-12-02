-- Prove2me | solution 1 for SquareMaximality.Boundary.DeterminantSeries.hasSum_positivePlacementTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:53:29.56663+00:00
-- url     : https://prove2.me/submissions/283db7bc-3399-4f1e-b67b-880c8a960c22

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Theorems.hex_b9.hex_a8.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_faceTraceTerm
import Theorems.hex_9d.hex_b0.Thm_SquareMaximality_Boundary_DeterminantSeries_faceTraceTerm_sub_eq_positivePlacementTerm
import Theorems.hex_cf.hex_6b.Thm_SquareMaximality_Boundary_card_markedFaces_add_card_unmarkedFaces


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.DeterminantSeries
open scoped BigOperators
namespace SquareMaximality.Boundary.DeterminantSeries
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint)
    (hfull : FaceAdjacencySpectralBound (faceIndices R S))
    (hunmarked : FaceAdjacencySpectralBound (unmarkedFaces R S V)) :
    HasSum (positivePlacementTerm R S V)
      ((markedFaces R S V).card * Real.log 4 -
        (Real.log (Matrix.det (fourIminusAdjacency (faceIndices R S))) -
          Real.log (Matrix.det
            (fourIminusAdjacency (unmarkedFaces R S V))))) := by
  have hfullSeries := hasSum_faceTraceTerm (faceIndices R S) hfull
  have hunmarkedSeries :=
    hasSum_faceTraceTerm (unmarkedFaces R S V) hunmarked
  have hsub := hfullSeries.sub hunmarkedSeries
  have hwalk := HasSum.congr_fun hsub
    (fun n => (faceTraceTerm_sub_eq_positivePlacementTerm R S V n).symm)
  convert hwalk using 1
  · rfl
  · have hcards := card_markedFaces_add_card_unmarkedFaces R S V
    have hcardsR : ((markedFaces R S V).card : ℝ) +
        ((unmarkedFaces R S V).card : ℝ) = (R : ℝ) * (S : ℝ) := by
      exact_mod_cast hcards
    rw [card_faceIndices]
    push_cast
    rw [← hcardsR]
    ring
end SquareMaximality.Boundary.DeterminantSeries
