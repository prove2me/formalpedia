-- Prove2me | solution 2 for SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:42:26.964643+00:00
-- url     : https://prove2.me/submissions/48610be4-3646-403c-be0d-d10fffd06fc0

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem solution (n N : ℕ)
    (πs : Fin (N + 1) → Equiv.Perm (Fin (n + 1))) (V : Fin (n + 1) → E) :
    iterVertices n (N + 1) πs V
      = stepVertices n (iterVertices n N (fun i => πs i.castSucc) V) (πs (Fin.last N)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
