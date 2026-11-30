-- Prove2me | solution 1 for SphereOddDegree.cochainCast_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:14:09.865335+00:00
-- url     : https://prove2.me/submissions/5e6ad27b-f508-4f28-8da9-0aa817cb8ea6

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ} (h : m = m')
    (φ ψ : singularCochainGroup R Z m) :
    cochainCast h (φ + ψ) = cochainCast h φ + cochainCast h ψ := by
  unfold cochainCast; rw [Preadditive.comp_add]
end SphereOddDegree
