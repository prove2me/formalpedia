-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:54:03.691995+00:00
-- url     : https://prove2.me/submissions/4c8da9f8-86e1-4758-a04c-94701a0914fe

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
theorem _root_.solution (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (j : Fin (n + 1)) :
    affineSubdivMap n π x j =
      ∑ k : Fin (n + 1), x k * prefixBarycenter n π k j := rfl
end SphereOddDegree.AffineBarycentricSubdivision
