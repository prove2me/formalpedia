-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_vertex_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:06.218429+00:00
-- url     : https://prove2.me/submissions/04c5cc24-e513-443e-b266-a2b266af5e1d

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_bb.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_coordinate_eq_sum_vertices

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (n N : Nat)
    (rho : Fin N → Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r j : Fin (n + 1))
    (hr : 0 < x r)
    (hj : 0 < affineCompMap n N rho
      (stdSimplex.vertex (S := Real) r) j) :
    0 < affineCompMap n N rho x j := by
  rw [affineCompMap_coordinate_eq_sum_vertices]
  let f : Fin (n + 1) → Real := fun k =>
    x k * affineCompMap n N rho (stdSimplex.vertex (S := Real) k) j
  change 0 < ∑ k, f k
  have hf_nonneg : ∀ k, 0 <= f k := by
    intro k
    exact mul_nonneg (stdSimplex.zero_le x k)
      (stdSimplex.zero_le
        (affineCompMap n N rho (stdSimplex.vertex (S := Real) k)) j)
  have hle : f r <= ∑ k, f k :=
    Finset.single_le_sum (fun k _ => hf_nonneg k) (Finset.mem_univ r)
  have hfr : 0 < f r := mul_pos hr hj
  exact lt_of_lt_of_le hfr hle
end SphereOddDegree.AffineBarycentricSubdivision
