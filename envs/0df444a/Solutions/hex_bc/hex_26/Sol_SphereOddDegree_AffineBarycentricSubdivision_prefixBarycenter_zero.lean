-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:49.279746+00:00
-- url     : https://prove2.me/submissions/6e20dcbb-da00-4a65-9da1-7fb07595484e

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    prefixBarycenter n π 0 = stdSimplex.vertex (S := ℝ) (π 0) := by
  have h1 : (0 : Fin (n + 1)).val + 1 = 1 := rfl
  have : Unique (Fin ((0 : Fin (n + 1)).val + 1)) := by
    rw [h1]
    infer_instance
  have hb : (stdSimplex.barycenter (X := Fin ((0 : Fin (n + 1)).val + 1)) (𝕜 := ℝ)) =
      stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [prefixBarycenter, hb, stdSimplex.map_vertex]
  rfl
end SphereOddDegree.AffineBarycentricSubdivision
