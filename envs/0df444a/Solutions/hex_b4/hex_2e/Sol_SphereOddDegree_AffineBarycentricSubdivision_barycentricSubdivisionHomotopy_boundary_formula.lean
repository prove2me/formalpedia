-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopy_boundary_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:50:32.546687+00:00
-- url     : https://prove2.me/submissions/cb1bd60c-898a-4809-891e-a0aea94ae7fc

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Theorems.hex_f7.hex_10.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionGenerator_zero
import Theorems.hex_e7.hex_80.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricHomotopyUniversal_zero
import Theorems.hex_01.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_pushSimplex_stdSimplexId
import Theorems.hex_e3.hex_7a.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_barycentricSubdivision
import Theorems.hex_7e.hex_9d.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_barycentricHomotopy
import Theorems.hex_ad.hex_4d.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricHomotopyUniversal_succ_eq
import Theorems.hex_cc.hex_eb.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_succ
import Theorems.hex_76.hex_b4.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_zero
import Theorems.hex_3f.hex_20.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_boundary_apply
import Theorems.hex_43.hex_e1.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_singularBoundary_eq_zero
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_8d.hex_ff.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopyLinearMap_apply_generator
import Theorems.hex_10.hex_3b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_generator
import Theorems.hex_ff.hex_b0.Thm_SphereOddDegree_AffineBarycentricSubdivision_boundary_barycentricSubdivision_apply
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_a6.hex_c8.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_coneLinearMap
import Theorems.hex_7a.hex_79.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_generator
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id



set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (c : singularChainGroup R X n) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
      + homotopyBoundaryTerm R X n c
    = c - (barycentricSubdivisionLinearMap R X n).hom c := by
  induction n generalizing X with
  | zero =>
    have gen : ∀ (X : TopCat.{0}) (σ : singularSimplices X 0),
        (singularBoundary R X 0).hom
            ((barycentricSubdivisionHomotopyLinearMap R X 0).hom (chainGenerator R X 0 σ))
          = chainGenerator R X 0 σ
            - (barycentricSubdivisionLinearMap R X 0).hom (chainGenerator R X 0 σ) := by
      intro X σ
      rw [barycentricSubdivisionHomotopyLinearMap_apply_generator,
          barycentricHomotopyUniversal_zero, map_zero, map_zero,
          barycentricSubdivisionLinearMap_generator, barycentricSubdivisionGenerator_zero,
          sub_self]
    rw [homotopyBoundaryTerm_zero, add_zero]
    have key : barycentricSubdivisionHomotopyLinearMap R X 0 ≫ singularBoundary R X 0
        = 𝟙 _ - barycentricSubdivisionLinearMap R X 0 := by
      apply Sigma.hom_ext; intro σ
      erw [Preadditive.comp_sub, Category.comp_id]
      have hval : ∀ (f g : ModuleCat.of R R ⟶ singularChainGroup R X 0),
          f.hom (1 : R) = g.hom (1 : R) → f = g := by
        intro f g h
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        have hf := f.hom.map_smul x (1 : R); have hg := g.hom.map_smul x (1 : R)
        simp at hf hg; rw [hf, hg, h]
      apply hval
      erw [ModuleCat.hom_comp, LinearMap.comp_apply,
           ModuleCat.hom_comp, LinearMap.comp_apply,
           ModuleCat.hom_sub, LinearMap.sub_apply,
           ModuleCat.hom_comp, LinearMap.comp_apply]
      exact gen X σ
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) c
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using h2
  | succ m IH =>
    have univ : (singularBoundary R (TopCat.of (Delta (m+1))) (m+1)).hom
          (barycentricHomotopyUniversal R (m+1))
        = chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))
          - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m+1))) (m+1)).hom
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))
          - (barycentricSubdivisionHomotopyLinearMap R (TopCat.of (Delta (m+1))) m).hom
              ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
                (chainGenerator R (TopCat.of (Delta (m+1))) (m+1)
                  (stdSimplexIdSingularSimplex (m+1)))) := by
      rw [barycentricHomotopyUniversal_succ_eq]
      set z := chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))
                - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m+1))) (m+1)).hom
                    (chainGenerator R (TopCat.of (Delta (m+1))) (m+1)
                      (stdSimplexIdSingularSimplex (m+1)))
                - (barycentricSubdivisionHomotopyLinearMap R (TopCat.of (Delta (m+1))) m).hom
                    ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
                      (chainGenerator R (TopCat.of (Delta (m+1))) (m+1)
                        (stdSimplexIdSingularSimplex (m+1)))) with hz
      have hboundaryz : (singularBoundary R (TopCat.of (Delta (m+1))) m).hom z = 0 := by
        rw [hz, map_sub, map_sub,
            boundary_barycentricSubdivision_apply R (TopCat.of (Delta (m+1))) m
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))]
        have hIH := IH (TopCat.of (Delta (m+1)))
          ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
            (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))))
        rw [homotopyBoundaryTerm_singularBoundary_eq_zero R (TopCat.of (Delta (m+1))) m
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))),
            add_zero] at hIH
        rw [hIH]; abel
      have hcone := DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom
          (singularBoundary_coneLinearMap R (m+1) m (deltaBarycenter (m+1)))) z
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
        ModuleCat.hom_id, LinearMap.id_apply] at hcone
      rw [hboundaryz, map_zero, add_zero] at hcone
      exact hcone
    have gen : ∀ (X : TopCat.{0}) (σ : singularSimplices X (m+1)),
        (singularBoundary R X (m+1)).hom
            ((barycentricSubdivisionHomotopyLinearMap R X (m+1)).hom (chainGenerator R X (m+1) σ))
          + (barycentricSubdivisionHomotopyLinearMap R X m).hom
              ((singularBoundary R X m).hom (chainGenerator R X (m+1) σ))
        = chainGenerator R X (m+1) σ
          - (barycentricSubdivisionLinearMap R X (m+1)).hom (chainGenerator R X (m+1) σ) := by
      intro X σ
      rw [barycentricSubdivisionHomotopyLinearMap_apply_generator]
      set f := TopCat.ofHom (singularSimplexAsContinuousMap X (m+1) σ)
      have hpush : pushSimplex f (m+1) (stdSimplexIdSingularSimplex (m+1)) = σ :=
        pushSimplex_stdSimplexId X (m+1) σ
      have hι : (singularChainMap R f (m+1)).hom
          (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))
          = chainGenerator R X (m+1) σ := by
        rw [singularChainMap_generator, hpush]
      rw [singularChainMap_boundary_apply R f (m+1) (barycentricHomotopyUniversal R (m+1)), univ,
          map_sub, map_sub, hι,
          singularChainMap_barycentricSubdivision R f (m+1)
            (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))),
          hι,
          singularChainMap_barycentricHomotopy R f m
            ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))),
          ← singularChainMap_boundary_apply R f m
            (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))),
          hι]
      abel
    rw [homotopyBoundaryTerm_succ]
    have key : barycentricSubdivisionHomotopyLinearMap R X (m+1) ≫ singularBoundary R X (m+1)
        + singularBoundary R X m ≫ barycentricSubdivisionHomotopyLinearMap R X m
        = 𝟙 _ - barycentricSubdivisionLinearMap R X (m+1) := by
      apply Sigma.hom_ext; intro σ
      erw [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id]
      have hval : ∀ (f g : ModuleCat.of R R ⟶ singularChainGroup R X (m + 1)),
          f.hom (1 : R) = g.hom (1 : R) → f = g := by
        intro f g h
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        have hf := f.hom.map_smul x (1 : R); have hg := g.hom.map_smul x (1 : R)
        simp at hf hg; rw [hf, hg, h]
      apply hval
      erw [ModuleCat.hom_add, LinearMap.add_apply,
           ModuleCat.hom_comp, LinearMap.comp_apply,
           ModuleCat.hom_comp, LinearMap.comp_apply,
           ModuleCat.hom_comp, LinearMap.comp_apply,
           ModuleCat.hom_comp, LinearMap.comp_apply,
           ModuleCat.hom_sub, LinearMap.sub_apply,
           ModuleCat.hom_comp, LinearMap.comp_apply]
      exact gen X σ
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) c
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id, LinearMap.id_apply] using h2
end SphereOddDegree.AffineBarycentricSubdivision
