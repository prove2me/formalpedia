-- Prove2me | solution 1 for SphereOddDegree.cochainCup_naturality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:04.462748+00:00
-- url     : https://prove2.me/submissions/822aea7c-b76f-46ed-a669-13d7050947dd

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Theorems.hex_6f.hex_56.Thm_SphereOddDegree_cochain_ext
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_26.hex_92.Thm_SphereOddDegree_cochainPullback_eval
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_2e.hex_29.Thm_SphereOddDegree_AlexanderWhitney_backSimplex_naturality
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_30.hex_1a.Thm_SphereOddDegree_AlexanderWhitney_frontSimplex_naturality
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


attribute [local simp] SphereOddDegree.cochainCup_eval

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (p q : ℕ) (φ : singularCochainGroup R Y p) (ψ : singularCochainGroup R Y q) :
    cochainPullback f (p + q) (cochainCup p q φ ψ)
      = cochainCup p q (cochainPullback f p φ) (cochainPullback f q ψ) := by
  apply cochain_ext; intro σ
  rw [cochainCup_eval, cochainPullback_eval, cochainCup_eval,
    cochainPullback_eval, cochainPullback_eval,
    frontSimplex_naturality f p q σ, backSimplex_naturality f p q σ]
end SphereOddDegree
