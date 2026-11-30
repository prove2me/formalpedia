-- Prove2me | solution 1 for SphereOddDegree.subChainToSmall_f_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:46:26.512141+00:00
-- url     : https://prove2.me/submissions/4d072251-2875-4418-9d1e-acfc7bfe68bd

import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Mathlib
import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution
    {𝒰 : OpenCoverData X} {S : Set X} (hS : S ∈ 𝒰.sets) (n : ℕ)
    (c : subChainSubmodule R X S n) :
    (((subChainToSmall 𝒰 S hS).f n).hom c).val = (c : singularChainGroup R X n) :=
  rfl
end SphereOddDegree
