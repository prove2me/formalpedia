-- Prove2me | solution 1 for P2M_SphereOddDegree_homology__cupHomologyLeft_a2159a12dd1f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:08:32.630481+00:00
-- url     : https://prove2.me/submissions/37bf9b2a-627d-47f7-8bd6-cd5d96b11125

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    (cochainCxZMod2 X).homologyπ p ≫ cupHomologyLeft X p q ψ hψ = cupLeftMor X p q ψ hψ :=
  ((cochainCxZMod2 X).homologyIsCokernel ((ComplexShape.up ℕ).prev p) p rfl).fac
    (CokernelCofork.ofπ (cupLeftMor X p q ψ hψ) (cupLeftMor_toCycles X p q ψ hψ))
    WalkingParallelPair.one
end SphereOddDegree
