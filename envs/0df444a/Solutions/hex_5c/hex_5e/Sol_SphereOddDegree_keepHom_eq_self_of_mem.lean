-- Prove2me | solution 1 for SphereOddDegree.keepHom_eq_self_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:07:05.206428+00:00
-- url     : https://prove2.me/submissions/472757a6-d0ab-4351-8a2c-d319f54074ed

import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
import Theorems.hex_63.hex_2e.Thm_SphereOddDegree_keepHom_generator
import Theorems.hex_af.hex_44.Thm_SphereOddDegree_subChainSubmodule_induction


set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {S : Set X}
    [DecidablePred (IsSubordinate (X := X) S (n := n))]
    {c : singularChainGroup R X n} (hc : c ∈ subChainSubmodule R X S n) :
    (keepHom R X (IsSubordinate S)).hom c = c := by
  refine subChainSubmodule_induction (S := S)
    (p := fun x => (keepHom R X (IsSubordinate S)).hom x = x) ?_ ?_ ?_ ?_ hc
  · intro σ hσ
    rw [keepHom_generator, if_pos hσ]
  · show (keepHom R X (IsSubordinate S)).hom 0 = 0
    rw [map_zero]
  · intro x y hx hy
    show (keepHom R X (IsSubordinate S)).hom (x + y) = x + y
    rw [map_add, hx, hy]
  · intro a x hx
    show (keepHom R X (IsSubordinate S)).hom (a • x) = a • x
    rw [map_smul, hx]
end SphereOddDegree
