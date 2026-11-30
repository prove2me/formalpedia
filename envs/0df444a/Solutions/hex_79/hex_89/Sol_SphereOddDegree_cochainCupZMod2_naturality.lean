-- Prove2me | solution 1 for SphereOddDegree.cochainCupZMod2_naturality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:40.068462+00:00
-- url     : https://prove2.me/submissions/2b5f0b3c-fe37-421b-a3e5-7ee8fa9993a2

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Theorems.hex_5d.hex_e2.Thm_SphereOddDegree_cochainCup_naturality

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y p) (ψ : singularCochainGroup (ZMod 2) Y q) :
    cochainPullback f (p + q) (cochainCupZMod2 p q φ ψ)
      = cochainCupZMod2 p q (cochainPullback f p φ) (cochainPullback f q ψ) :=
  cochainCup_naturality f p q φ ψ
end SphereOddDegree
