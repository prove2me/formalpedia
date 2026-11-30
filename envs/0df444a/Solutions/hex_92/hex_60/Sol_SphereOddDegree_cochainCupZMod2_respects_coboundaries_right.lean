-- Prove2me | solution 1 for SphereOddDegree.cochainCupZMod2_respects_coboundaries_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:18:58.934208+00:00
-- url     : https://prove2.me/submissions/28f33e0c-5d9d-4eb0-9af6-355b731b7295

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_b2.hex_c9.Thm_P2M_SphereOddDegree_cochainCupZMod2_coboundary_right__fd790c8821af
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ
import Theorems.hex_cf.hex_58.Thm_SphereOddDegree_cochainCup_add_right


set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p)
    (ψ : singularCochainGroup (ZMod 2) X (q + 1))
    (η : singularCochainGroup (ZMod 2) X q)
    (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    cochainCup p (q + 1) φ (ψ + cochainCoboundary (ZMod 2) X q η)
      = cochainCup p (q + 1) φ ψ
        + cochainCast (aw_degree_right_succ p q).symm
            (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ η)) := by
  rw [cochainCup_add_right, cochainCupZMod2_coboundary_right' p q φ η hφ]
end SphereOddDegree
