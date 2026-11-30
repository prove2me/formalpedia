-- Prove2me | solution 1 for SphereOddDegree.kroneckerMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:41:30.731358+00:00
-- url     : https://prove2.me/submissions/700bfde2-4f56-45d3-bb85-b56f9fa3cbe2

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Theorems.hex_f4.hex_d9.Thm_SphereOddDegree_homology_hom_ext
import Theorems.hex_2f.hex_8c.Thm_SphereOddDegree_kroneckerMap_cocycleClass
import Theorems.hex_29.hex_ac.Thm_SphereOddDegree_chainCxZMod2_iCycles_split
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
import Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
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
import Theorems.hex_d0.hex_96.Thm_SphereOddDegree_cupPowZMod2_succ
import Theorems.hex_4c.hex_9e.Thm_SphereOddDegree_cupPowZMod2_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.cochainCast_cast
attribute [local simp] SphereOddDegree.cochainCast_zero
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
attribute [local simp] SphereOddDegree.cupPowZMod2_succ
attribute [local simp] SphereOddDegree.cupPowZMod2_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id



set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) :
    Function.Surjective (kroneckerMap X n).hom := by
  intro g
  obtain ⟨s, hs⟩ := chainCxZMod2_iCycles_split X n
  let g_mor : (chainCxZMod2 X).homology n ⟶ ModuleCat.of (ZMod 2) (ZMod 2) := ModuleCat.ofHom g
  set φ : singularCochainGroup (ZMod 2) X n :=
    s ≫ (chainCxZMod2 X).homologyπ n ≫ g_mor with hφdef
  have h_r_iCycles : (chainCxZMod2 X).iCycles n ≫ φ
      = (chainCxZMod2 X).homologyπ n ≫ g_mor := by
    change ((chainCxZMod2 X).iCycles n ≫ s) ≫ (chainCxZMod2 X).homologyπ n ≫ g_mor = _
    rw [hs, Category.id_comp]
  have h_phi_cocycle : cochainCoboundary (ZMod 2) X n φ = 0 := by
    have hto := (chainCxZMod2 X).toCycles_i (n + 1) n
    have hzero := HomologicalComplex.toCycles_comp_homologyπ (chainCxZMod2 X) (n + 1) n
    have h_to_assoc : (chainCxZMod2 X).d (n + 1) n ≫ φ
        = (chainCxZMod2 X).toCycles (n + 1) n ≫ ((chainCxZMod2 X).iCycles n ≫ φ) := by
      have := congrArg (fun (f : (chainCxZMod2 X).X (n + 1) ⟶ (chainCxZMod2 X).X n) => f ≫ φ) hto
      simp only [Category.assoc] at this
      exact this.symm
    have h_hom_assoc : (chainCxZMod2 X).toCycles (n + 1) n ≫ ((chainCxZMod2 X).homologyπ n ≫ g_mor)
        = ((chainCxZMod2 X).toCycles (n + 1) n ≫ (chainCxZMod2 X).homologyπ n) ≫ g_mor :=
      (Category.assoc _ _ _).symm
    have hzero_comp : ((chainCxZMod2 X).toCycles (n + 1) n ≫ (chainCxZMod2 X).homologyπ n) ≫ g_mor = 0 := by
      have := congrArg (fun (f : (chainCxZMod2 X).X (n + 1) ⟶ (chainCxZMod2 X).homology n) => f ≫ g_mor) hzero
      exact this.trans zero_comp
    change (chainCxZMod2 X).d (n + 1) n ≫ φ = 0
    rw [h_to_assoc, h_r_iCycles, h_hom_assoc, hzero_comp]
  refine ⟨cocycleClass X n φ h_phi_cocycle, ?_⟩
  rw [kroneckerMap_cocycleClass]
  have hkf : kroneckerFunctional X n φ h_phi_cocycle = g_mor := by
    apply homology_hom_ext
    have hfac := kroneckerFunctional_homologyπ X n φ h_phi_cocycle
    exact hfac.trans h_r_iCycles
  have hkf_hom := congrArg (fun (f : homologyZMod2 X n ⟶ ModuleCat.of (ZMod 2) (ZMod 2)) => f.hom) hkf
  dsimp [g_mor] at hkf_hom
  exact hkf_hom
end SphereOddDegree
