-- Prove2me | solution 1 for SquareMaximality.Boundary.SpectralBound.toBoundaryDeterminantSeriesInputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:57:55.690458+00:00
-- url     : https://prove2.me/submissions/44609821-8461-4656-86eb-7ebd8d7a33bb

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Theorems.hex_3f.hex_13.Thm_SquareMaximality_Boundary_SpectralBound_logRatio_of_dualDeterminants
import Theorems.hex_1b.hex_52.Thm_SquareMaximality_Boundary_DeterminantSeries_logRatio_of_dualDeterminants


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators
namespace SquareMaximality.Boundary.SpectralBound
theorem _root_.solution
    {κ : ℝ} {R S : ℕ} {A : Finset Point}
    (d : DeterminantSeries.BoundaryDualDeterminantIdentities R S A)
    (walkEntropy : HasSum evenClosedWordTerm (Real.log 4 - κ)) :
    BoundaryDeterminantSeriesInputs κ R S A where
  logRatio := logRatio_of_dualDeterminants d
  walkEntropy := walkEntropy
end SquareMaximality.Boundary.SpectralBound
