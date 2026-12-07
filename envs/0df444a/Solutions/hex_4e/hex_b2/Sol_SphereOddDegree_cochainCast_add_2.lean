-- Prove2me | solution 2 for SphereOddDegree.cochainCast_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:47:44.935038+00:00
-- url     : https://prove2.me/submissions/8c352906-28c4-4fb8-83a5-eac3bd44a941

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ} (h : m = m')
    (φ ψ : singularCochainGroup R Z m) :
    cochainCast h (φ + ψ) = cochainCast h φ + cochainCast h ψ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
