-- Prove2me | solution 1 for SquareMaximality.Boundary.DeterminantSeries.faceTraceTerm_sub_eq_positivePlacementTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:52:31.923603+00:00
-- url     : https://prove2.me/submissions/f66e81e5-0fc7-42b4-b95a-5980bb37286d

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Theorems.hex_51.hex_ed.Thm_SquareMaximality_Boundary_trace_walks_real


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.DeterminantSeries
open scoped BigOperators
namespace SquareMaximality.Boundary.DeterminantSeries
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    faceTraceTerm (faceIndices R S) n -
      faceTraceTerm (unmarkedFaces R S V) n =
        positivePlacementTerm R S V n := by
  unfold faceTraceTerm matrixTraceTerm positivePlacementTerm
  rw [← sub_div, trace_walks_real]
end SquareMaximality.Boundary.DeterminantSeries
