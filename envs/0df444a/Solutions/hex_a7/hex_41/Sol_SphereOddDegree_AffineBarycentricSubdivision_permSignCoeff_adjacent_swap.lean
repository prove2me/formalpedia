-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.permSignCoeff_adjacent_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:12:07.366193+00:00
-- url     : https://prove2.me/submissions/342328cb-ae80-4537-8da8-302b2dd6bc2d

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Theorems.hex_2e.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSign_int_adjacent_swap

set_option autoImplicit true
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    permSignCoeff R ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
      = - permSignCoeff R π := by
  have h := permSign_int_adjacent_swap π i
  unfold permSignCoeff
  have h2 := congrArg (fun z : ℤ => (z : R)) h
  push_cast at h2
  convert h2 using 2
end SphereOddDegree.AffineBarycentricSubdivision
