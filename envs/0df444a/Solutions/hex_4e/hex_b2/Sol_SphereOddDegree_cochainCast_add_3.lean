-- Prove2me | solution 3 for SphereOddDegree.cochainCast_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:53:56.779542+00:00
-- url     : https://prove2.me/submissions/b02d98d6-ff0c-4f98-9b4d-a1ef5d0d3917

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ} (h : m = m')
    (φ ψ : singularCochainGroup R Z m) :
    cochainCast h (φ + ψ) = cochainCast h φ + cochainCast h ψ := by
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
  | (try unfold cochainCast; first | rfl | omega | ring | norm_num | simp_all | grind)
