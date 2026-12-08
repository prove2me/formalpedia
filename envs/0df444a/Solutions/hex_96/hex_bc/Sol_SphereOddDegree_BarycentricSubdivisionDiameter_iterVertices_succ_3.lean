-- Prove2me | solution 3 for SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:39:01.576201+00:00
-- url     : https://prove2.me/submissions/b6c1da0f-cbef-43f4-a150-cf05c93ab2b1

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold iterVertices; try unfold stepVertices; try unfold i.castSucc; first | rfl | omega | ring | norm_num | simp_all | grind)
