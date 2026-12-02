-- Prove2me | solution 1 for SquareMaximality.Boundary.SpectralBound.latticeStep_injective_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:49:11.480707+00:00
-- url     : https://prove2.me/submissions/c3c543a4-aeb4-4429-b8f6-b29968da1d5a

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Theorems.hex_c9.hex_4b.Thm_SquareMaximality_Boundary_SpectralBound_latticeStep_vector
import Theorems.hex_c0.hex_8b.Thm_SquareMaximality_Boundary_SpectralBound_latticePointToPoint_injective

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators
namespace SquareMaximality.Boundary.SpectralBound
theorem _root_.solution {z w₁ w₂ : LatticePoint}
    (h₁ : faceLattice.Adj z w₁) (h₂ : faceLattice.Adj z w₂)
    (hstep : latticeStep z w₁ = latticeStep z w₂) : w₁ = w₂ := by
  apply latticePointToPoint_injective
  have hv₁ := latticeStep_vector h₁
  have hv₂ := latticeStep_vector h₂
  rw [hstep] at hv₁
  rw [hv₁] at hv₂
  exact sub_left_injective hv₂
end SquareMaximality.Boundary.SpectralBound
