-- Prove2me | solution 1 for SquareMaximality.Boundary.DeterminantSeries.RefinedBoundaryDeterminantSeriesInputs.toBoundaryDeterminantSeriesInputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:56:41.249412+00:00
-- url     : https://prove2.me/submissions/d06a1ba9-60c9-45c5-b70b-65dd0285f288

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Theorems.hex_1b.hex_52.Thm_SquareMaximality_Boundary_DeterminantSeries_logRatio_of_dualDeterminants

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.DeterminantSeries
open scoped BigOperators
open SquareMaximality.Boundary.DeterminantSeries.RefinedBoundaryDeterminantSeriesInputs
variable {κ : ℝ} {R S : ℕ} {A : Finset Point}
namespace SquareMaximality.Boundary.DeterminantSeries.RefinedBoundaryDeterminantSeriesInputs
theorem _root_.solution
    (d : RefinedBoundaryDeterminantSeriesInputs R S A)
    (walkEntropy : HasSum evenClosedWordTerm (Real.log 4 - κ)) :
    BoundaryDeterminantSeriesInputs κ R S A where
  logRatio := logRatio_of_dualDeterminants d.dualDeterminants
    d.fullSpectral d.unmarkedSpectral
  walkEntropy := walkEntropy
end SquareMaximality.Boundary.DeterminantSeries.RefinedBoundaryDeterminantSeriesInputs
