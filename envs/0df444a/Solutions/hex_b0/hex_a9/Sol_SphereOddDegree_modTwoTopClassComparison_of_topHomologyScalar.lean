-- Prove2me | solution 1 for SphereOddDegree.modTwoTopClassComparison_of_topHomologyScalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:03:54.840793+00:00
-- url     : https://prove2.me/submissions/37490d43-ef17-4812-8521-b40cf30912ba

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_71.hex_47.Thm_SphereOddDegree_GradedCupPullback_pow_succ
import Theorems.hex_27.hex_e0.Thm_SphereOddDegree_GradedCupPullback_pow_zero
import Theorems.hex_13.hex_82.Thm_SphereOddDegree_SphereOrientation_degreeTop_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_77.hex_72.Thm_SphereOddDegree_classifyingHomAb_of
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
import Theorems.hex_89.hex_e4.Thm_SphereOddDegree_degreeMonoidHomTop_apply
import Theorems.hex_4e.hex_fa.Thm_SphereOddDegree_degreeOfIsoTop_id
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_e0.hex_3b.Thm_SphereOddDegree_inducedOnRPFiberEquiv_apply
import Theorems.hex_90.hex_41.Thm_SphereOddDegree_inducedOnRPFiberMap_coe
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_31.hex_d6.Thm_SphereOddDegree_kroneckerMap_naturality_apply
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_31.hex_f3.Thm_SphereOddDegree_modelAlpha_pow_succ_eq_zero
import Theorems.hex_a6.hex_97.Thm_SphereOddDegree_modelAlpha_zero_eq_zero
import Theorems.hex_d1.hex_02.Thm_SphereOddDegree_modelTopClass_one
import Theorems.hex_fc.hex_ad.Thm_SphereOddDegree_modelTopClass_zero
import Theorems.hex_8e.hex_23.Thm_SphereOddDegree_projLiftPath_zero
import Theorems.hex_00.hex_b2.Thm_SphereOddDegree_projMonodromyEquiv_apply
import Theorems.hex_c3.hex_48.Thm_SphereOddDegree_projMonodromyHom_apply
import Theorems.hex_bd.hex_f6.Thm_SphereOddDegree_projMonodromy_symm_apply_left
import Theorems.hex_ff.hex_39.Thm_SphereOddDegree_projMonodromy_symm_apply_right
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_63.hex_72.Thm_SphereOddDegree_rpTopPullback_antipodal
import Theorems.hex_84.hex_da.Thm_SphereOddDegree_rpTopPullback_id
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_succ
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_zero
attribute [local simp] SphereOddDegree.SphereOrientation.degreeTop_id
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.classifyingHomAb_of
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
attribute [local simp] SphereOddDegree.degreeMonoidHomTop_apply
attribute [local simp] SphereOddDegree.degreeOfIsoTop_id
attribute [local simp] SphereOddDegree.degreeOfIso_id
attribute [local simp] SphereOddDegree.degreeRingEquivOfIso_apply
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.inducedOnRPFiberEquiv_apply
attribute [local simp] SphereOddDegree.inducedOnRPFiberMap_coe
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.modelAlpha_pow_succ_eq_zero
attribute [local simp] SphereOddDegree.modelAlpha_zero_eq_zero
attribute [local simp] SphereOddDegree.modelTopClass_one
attribute [local simp] SphereOddDegree.modelTopClass_zero
attribute [local simp] SphereOddDegree.projLiftPath_zero
attribute [local simp] SphereOddDegree.projMonodromyEquiv_apply
attribute [local simp] SphereOddDegree.projMonodromyHom_apply
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_left
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_right
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.rpTopPullback_antipodal
attribute [local simp] SphereOddDegree.rpTopPullback_id
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply



set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (h : ModTwoTopHomologyScalar e) :
    ModTwoTopClassComparison e := by
  intro f c hfix hc
  set X : TopCat := TopCat.of (Sphere n) with hX
  set ψ := (kroneckerMap X n).hom c with hψ
  have hψne : ψ ≠ 0 := by
    intro hcontra
    apply hc
    have hinj := kroneckerMap_injective (TopCat.of (Sphere n)) n
    exact hinj (hcontra.trans (map_zero (kroneckerMap (TopCat.of (Sphere n)) n).hom).symm)
  have hnat := kroneckerMap_naturality_apply (TopCat.ofHom f) n c
  have hfix' : (cohPullback (TopCat.ofHom f) n).hom c = c := hfix
  rw [hfix'] at hnat
  set d : ZMod 2 := (degreeOfIso e f : ZMod 2) with hd
  have key : ∀ z, ψ z = d * ψ z := by
    intro z
    have h1 : ψ z = ψ ((homologyPushZMod2 (TopCat.ofHom f) n).hom z) := by
      have := DFunLike.congr_fun hnat z
      simpa [LinearMap.comp_apply] using this
    rw [h f z, map_smul, smul_eq_mul] at h1
    exact h1
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hψne
  rw [LinearMap.zero_apply] at hz
  have hw1 : ψ z = 1 := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (ψ z) with h0 | h0
    · exact absurd h0 hz
    · exact h0
  have hk := key z
  rw [hw1, mul_one] at hk
  exact hk.symm
end SphereOddDegree
