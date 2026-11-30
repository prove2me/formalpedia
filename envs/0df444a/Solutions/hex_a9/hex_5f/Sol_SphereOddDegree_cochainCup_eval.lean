-- Prove2me | solution 1 for SphereOddDegree.cochainCup_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:52:43.973579+00:00
-- url     : https://prove2.me/submissions/f060869e-7ec6-4594-adef-6377905a46fa

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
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


attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q)
    (σ : singularSimplices Z (p + q)) :
    cochainEval (p + q) (cochainCup p q φ ψ) σ
      = cochainEval p φ (frontSimplex Z p q σ) * cochainEval q ψ (backSimplex Z p q σ) := by
  dsimp [cochainEval, cochainCup]
  have h := congrArg (fun (f : ModuleCat.of R R ⟶ ModuleCat.of R R) => f.hom (1 : R))
    (Sigma.ι_desc (fun (σ : singularSimplices Z (p + q)) =>
      ModuleCat.ofHom ((cochainEval p φ (frontSimplex Z p q σ)
        * cochainEval q ψ (backSimplex Z p q σ)) • (LinearMap.id : R →ₗ[R] R))) σ)
  dsimp at h
  have hone : cochainEval p φ (frontSimplex Z p q σ) * cochainEval q ψ (backSimplex Z p q σ) * (1 : R)
      = cochainEval p φ (frontSimplex Z p q σ) * cochainEval q ψ (backSimplex Z p q σ) := mul_one _
  exact hone ▸ h
end SphereOddDegree
