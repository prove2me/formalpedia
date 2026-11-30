-- Prove2me | solution 1 for SphereOddDegree.smallChainsInclusion_surjective_on_homology
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:44.392834+00:00
-- url     : https://prove2.me/submissions/5c838ab8-b297-4487-9b41-62402c75764d

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
import Theorems.hex_8a.hex_bf.Thm_SphereOddDegree_homologyMapInDegree_apply
import Theorems.hex_8e.hex_0c.Thm_P2M_SphereOddDegree_homology__surjective_0dd9c236c1c7
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_fe.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompLinear_zero
import Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_b2.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivLinear_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_f5.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_zero
import Theorems.hex_d7.hex_ef.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_zero
import Theorems.hex_bf.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIter_induces_identity_on_homology
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_19.hex_dc.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_iteratedSubdivision_chain_mem_smallChains
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_db.hex_ec.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_affineSummandSimplex
import Theorems.hex_ef.hex_f3.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_barycentricSubdivSimplex
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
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
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivLinear_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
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
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply



set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Surjective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) := by
  intro y
  -- Lift `y` to a cycle `z` in the full singular complex.
  obtain ⟨z, hz⟩ := homologyπ_surjective (singularChainComplex R X) n y
  -- The underlying singular chain of `z`, and its cycle condition `∂c = 0`.
  set c := ((singularChainComplex R X).iCycles n).hom z with hcdef
  have hcyc : ((singularChainComplex R X).d n ((ComplexShape.down ℕ).next n)).hom c = 0 := by
    have h := HomologicalComplex.iCycles_d (singularChainComplex R X) n
      ((ComplexShape.down ℕ).next n)
    have h2 := congrArg (fun m => m.hom z) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h2
    exact h2
  -- Choose `N` such that `sdᴺ c` is a small chain.
  obtain ⟨N, hN⟩ := exists_iteratedSubdivision_chain_mem_smallChains 𝒰 R n c
  -- The small chain `cS = sdᴺ c`, as an element of the small-chain submodule.
  set cS : (smallChainComplex R X 𝒰).X n :=
    ⟨barycentricSubdivisionIterLinearMap R X N n c, hN⟩ with hcS
  -- `cS` is a cycle in the small complex.
  have hcond : (ConcreteCategory.hom ((forget₂ (ModuleCat.{0} R) Ab).map
      ((smallChainComplex R X 𝒰).d n ((ComplexShape.down ℕ).next n)))) cS = 0 := by
    show ((smallChainComplex R X 𝒰).d n ((ComplexShape.down ℕ).next n)).hom cS = 0
    have hinj : Function.Injective
        ((smallChainsInclusion R X 𝒰).f ((ComplexShape.down ℕ).next n)).hom := by
      intro a b hab; exact Subtype.ext hab
    apply hinj
    rw [map_zero]
    have hcomm := (smallChainsInclusion R X 𝒰).comm n ((ComplexShape.down ℕ).next n)
    have hcomm2 := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom hcomm.symm) cS
    erw [ModuleCat.hom_comp, LinearMap.comp_apply,
         ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm2
    rw [hcomm2]
    have hiota : ((smallChainsInclusion R X 𝒰).f n).hom cS
        = barycentricSubdivisionIterLinearMap R X N n c := rfl
    rw [hiota]
    -- `(∂ ∘ sdᴺ) c = (sdᴺ ∘ ∂) c = sdᴺ 0 = 0`.
    have hsdc : barycentricSubdivisionIterLinearMap R X N n c
        = ((barycentricSubdivisionIterChainMap R X N).f n).hom c := rfl
    rw [hsdc]
    have hsd := (barycentricSubdivisionIterChainMap R X N).comm n
      ((ComplexShape.down ℕ).next n)
    have hsd2 := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom hsd) c
    erw [ModuleCat.hom_comp, LinearMap.comp_apply,
         ModuleCat.hom_comp, LinearMap.comp_apply] at hsd2
    rw [hsd2]
    erw [LinearMap.comp_apply]
    erw [show ((singularChainComplex R X).d n ((ComplexShape.down ℕ).next n)).hom' c = 0 from hcyc, map_zero]
  -- The small cycle.
  set zSmall := (smallChainComplex R X 𝒰).cyclesMk cS ((ComplexShape.down ℕ).next n) rfl hcond
    with hzSmall
  refine ⟨((smallChainComplex R X 𝒰).homologyπ n).hom zSmall, ?_⟩
  rw [homologyMapInDegree_apply]
  -- Naturality of `homologyπ` for the inclusion.
  have hnat := HomologicalComplex.homologyπ_naturality (smallChainsInclusion R X 𝒰) n
  have hnat2 := congrArg (fun m => m.hom zSmall) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat2
  rw [hnat2]
  -- The image cycle `cyclesMap ι zSmall` equals `cyclesMap sdᴺ z` (both have
  -- underlying chain `sdᴺ c`); use that `iCycles` is mono (injective).
  have hcyceq : (HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n).hom zSmall
      = (HomologicalComplex.cyclesMap (barycentricSubdivisionIterChainMap R X N) n).hom z := by
    apply (ModuleCat.mono_iff_injective ((singularChainComplex R X).iCycles n)).mp inferInstance
    have hL := HomologicalComplex.cyclesMap_i (smallChainsInclusion R X 𝒰) n
    have hL2 := congrArg (fun m => m.hom zSmall) hL
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hL2
    have hR := HomologicalComplex.cyclesMap_i (barycentricSubdivisionIterChainMap R X N) n
    have hR2 := congrArg (fun m => m.hom z) hR
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hR2
    rw [hL2, hR2]
    have hik : ((smallChainComplex R X 𝒰).iCycles n).hom zSmall = cS := by
      have := HomologicalComplex.i_cyclesMk (smallChainComplex R X 𝒰) cS
        ((ComplexShape.down ℕ).next n) rfl hcond
      exact this
    rw [hik, smallChainsInclusion_f_apply]
    rfl
  rw [hcyceq]
  -- Naturality of `homologyπ` for `sdᴺ`, then `sdᴺ = id` on homology.
  have hnatsd := HomologicalComplex.homologyπ_naturality
    (barycentricSubdivisionIterChainMap R X N) n
  have hnatsd2 := congrArg (fun m => m.hom z) hnatsd
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnatsd2
  rw [← hnatsd2, hz, barycentricSubdivisionIter_induces_identity_on_homology]
  simp
end SphereOddDegree
