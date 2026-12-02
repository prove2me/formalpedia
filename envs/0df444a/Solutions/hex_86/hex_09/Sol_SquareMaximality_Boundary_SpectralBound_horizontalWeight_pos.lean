-- Prove2me | solution 1 for SquareMaximality.Boundary.SpectralBound.horizontalWeight_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:45:14.888861+00:00
-- url     : https://prove2.me/submissions/a21ff633-b7f1-4471-b6af-c663a7c92628

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators
namespace SquareMaximality.Boundary.SpectralBound
theorem _root_.solution {R S : ℕ} {z : LatticePoint}
    (hz : z ∈ faceIndices R S) : 0 < horizontalWeight R z := by
  have hx : z.1 < R := by
    rw [mem_faceIndices] at hz
    omega
  have hxR : (z.1 : ℝ) < (R : ℝ) := by exact_mod_cast hx
  unfold horizontalWeight
  positivity
end SquareMaximality.Boundary.SpectralBound
