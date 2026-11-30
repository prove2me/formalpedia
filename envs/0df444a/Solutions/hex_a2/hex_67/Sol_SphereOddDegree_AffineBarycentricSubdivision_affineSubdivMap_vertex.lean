-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:45.01574+00:00
-- url     : https://prove2.me/submissions/e4f92c07-77ce-4e4e-954f-1b08c12d47fa

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    affineSubdivMap n π (stdSimplex.vertex (S := ℝ) k) = prefixBarycenter n π k := by
  apply stdSimplex.ext
  funext j
  simp only [affineSubdivMap_apply]
  rw [Finset.sum_eq_single k]
  · simp [stdSimplex.vertex]
  · intro b _ hb
    simp [stdSimplex.vertex, Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ k) h
end SphereOddDegree.AffineBarycentricSubdivision
