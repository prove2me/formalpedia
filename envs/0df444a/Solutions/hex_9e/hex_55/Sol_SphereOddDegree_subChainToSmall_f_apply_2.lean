-- Prove2me | solution 2 for SphereOddDegree.subChainToSmall_f_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:17.278727+00:00
-- url     : https://prove2.me/submissions/349ec106-81f0-4728-9b6e-84b693e0c415

import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Mathlib
import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
theorem solution
    {𝒰 : OpenCoverData X} {S : Set X} (hS : S ∈ 𝒰.sets) (n : ℕ)
    (c : subChainSubmodule R X S n) :
    (((subChainToSmall 𝒰 S hS).f n).hom c).val = (c : singularChainGroup R X n) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold singularChainGroup; first | rfl | simp_all | ring | omega | grind | aesop)
