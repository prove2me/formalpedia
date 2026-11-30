-- Prove2me | solution 1 for SphereOddDegree.cochainCast_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:37:07.403132+00:00
-- url     : https://prove2.me/submissions/2558ada6-750a-4a03-96a6-f1a7880145b3

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') (φ : singularCochainGroup R Z m) :
    cochainCast h.symm (cochainCast h φ) = φ := by
  unfold cochainCast
  rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
end SphereOddDegree
