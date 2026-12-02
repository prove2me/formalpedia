-- Prove2me | solution 1 for SquareMaximality.Boundary.SpectralBound.sum_neighbor_horizontalWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:50:08.883159+00:00
-- url     : https://prove2.me/submissions/a0c33dd8-b0f1-4c82-8e62-de3c5da418e7

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Theorems.hex_97.hex_a7.Thm_SquareMaximality_Boundary_SpectralBound_directionWeight_nonneg
import Theorems.hex_39.hex_20.Thm_SquareMaximality_Boundary_SpectralBound_sum_directionWeight
import Theorems.hex_bf.hex_60.Thm_SquareMaximality_Boundary_SpectralBound_latticeStep_injective_at
import Theorems.hex_8a.hex_87.Thm_SquareMaximality_Boundary_SpectralBound_horizontalWeight_of_adjacent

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
    {R S : ℕ} {U : Finset LatticePoint}
    (hU : U ⊆ faceIndices R S) (z : {p // p ∈ U}) :
    ∑ w ∈ (faceGraph U).neighborFinset z, horizontalWeight R w.1 ≤
      4 * horizontalWeight R z.1 - 2 := by
  classical
  let step : {p // p ∈ U} → Step := fun w => latticeStep z.1 w.1
  have hz : z.1 ∈ faceIndices R S := hU z.2
  have hinj : Set.InjOn step (↑((faceGraph U).neighborFinset z) :
      Set {p // p ∈ U}) := by
    intro w₁ hw₁ w₂ hw₂ heq
    apply Subtype.ext
    have h₁ := ((faceGraph U).mem_neighborFinset z w₁).mp hw₁
    have h₂ := ((faceGraph U).mem_neighborFinset z w₂).mp hw₂
    change faceLattice.Adj z.1 w₁.1 at h₁
    change faceLattice.Adj z.1 w₂.1 at h₂
    exact latticeStep_injective_at h₁ h₂ heq
  calc
    ∑ w ∈ (faceGraph U).neighborFinset z, horizontalWeight R w.1 =
        ∑ w ∈ (faceGraph U).neighborFinset z,
          directionWeight R z.1 (step w) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hadj := ((faceGraph U).mem_neighborFinset z w).mp hw
      change faceLattice.Adj z.1 w.1 at hadj
      exact horizontalWeight_of_adjacent hadj
    _ = ∑ d ∈ ((faceGraph U).neighborFinset z).image step,
          directionWeight R z.1 d := by
      exact (Finset.sum_image hinj).symm
    _ ≤ ∑ d : Step, directionWeight R z.1 d := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun d _hd _hnot => directionWeight_nonneg hz d)
    _ = 4 * horizontalWeight R z.1 - 2 :=
      sum_directionWeight R z.1
end SquareMaximality.Boundary.SpectralBound
