-- Prove2me | solution 1 for NRR.Topology.exists_zero_closedBall_of_inner_pos_on_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:23:07.638054+00:00
-- url     : https://prove2.me/submissions/3a333093-a75c-4cfd-b6b6-2a00fd1858e8

import Mathlib
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Definitions.hex_94.hex_15.Def_NRR_Topology_OutwardFieldZero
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
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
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
import Theorems.hex_71.hex_47.Thm_SphereOddDegree_GradedCupPullback_pow_succ
import Theorems.hex_27.hex_e0.Thm_SphereOddDegree_GradedCupPullback_pow_zero
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_0b.hex_3e.Thm_SphereOddDegree_SphereDegreeSetup_degreeTopCat_id
import Theorems.hex_b4.hex_42.Thm_SphereOddDegree_SphereDegreeSetup_degree_id
import Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
import Theorems.hex_13.hex_82.Thm_SphereOddDegree_SphereOrientation_degreeTop_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
import Theorems.hex_4e.hex_9e.Thm_SphereOddDegree_SphereSuspensionTower_degreeSetup_orientation
import Theorems.hex_47.hex_47.Thm_SphereOddDegree_SphereSuspensionTower_isoSucc_zero
import Theorems.hex_ff.hex_2a.Thm_SphereOddDegree_SphereSuspensionTower_orientation_iso
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_37.hex_62.Thm_SphereOddDegree_aug_generator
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
import Theorems.hex_14.hex_71.Thm_SphereOddDegree_degreePos_const
import Theorems.hex_d9.hex_24.Thm_SphereOddDegree_degreePos_homotopy
import Theorems.hex_e8.hex_6a.Thm_SphereOddDegree_degreePos_id
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_e0.hex_3b.Thm_SphereOddDegree_inducedOnRPFiberEquiv_apply
import Theorems.hex_90.hex_41.Thm_SphereOddDegree_inducedOnRPFiberMap_coe
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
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
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
import Theorems.hex_d7.hex_e7.Thm_SphereOddDegree_sphereTopHomologyIso_of_pos_eq
import Theorems.hex_47.hex_03.Thm_SphereOddDegree_sphereTopHomologyIso_unconditional_eq
import Theorems.hex_9e.hex_55.Thm_SphereOddDegree_subChainToSmall_f_apply
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local ext] SphereOddDegree.RP.hom_ext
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
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_succ
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_zero
attribute [local simp] SphereOddDegree.SphereDegreeSetup.degreeTopCat_id
attribute [local simp] SphereOddDegree.SphereDegreeSetup.degree_id
attribute [local simp] SphereOddDegree.SphereOrientation.degreeTop_id
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.SphereOrientationPos.degree_id
attribute [local simp] SphereOddDegree.SphereSuspensionTower.degreeSetup_orientation
attribute [local simp] SphereOddDegree.SphereSuspensionTower.isoSucc_zero
attribute [local simp] SphereOddDegree.SphereSuspensionTower.orientation_iso
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.aug_generator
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
attribute [local simp] SphereOddDegree.degreePos_id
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
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply
attribute [local simp] SphereOddDegree.sphereTopHomologyIso_of_pos_eq
attribute [local simp] SphereOddDegree.sphereTopHomologyIso_unconditional_eq
attribute [local simp] SphereOddDegree.subChainToSmall_f_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply



set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
noncomputable section
open Metric RealInnerProductSpace
open NRR
open NRR.Topology
open SphereOddDegree
variable {d : Nat}
namespace NRR.Topology
theorem _root_.solution
    (hd : 1 ≤ d)
    (F : Ambient d → Ambient d)
    (hF : Continuous F)
    (hout : ∀ x : Ambient d, ‖x‖ = 1 → 0 < inner Real x (F x)) :
    ∃ x : Ambient d, x ∈ closedBall 0 1 ∧ F x = 0 := by
  by_contra hzero
  push Not at hzero
  have hFne : ∀ x : SphereOddDegree.Disk d, F x.1 ≠ 0 := by
    intro x hx
    exact hzero x.1 x.2 hx

  let r : C(SphereOddDegree.Disk d, Sphere d) :=
    radialNormalizeMap (fun x => F x.1)
      (hF.comp continuous_subtype_val) hFne

  let incl : C(Sphere d, SphereOddDegree.Disk d) :=
    ⟨fun x => ⟨x.1, by
        have hxnorm : ‖(x.1 : Ambient d)‖ = 1 := by
          simp
        simp⟩,
      Continuous.subtype_mk continuous_subtype_val (by
        intro x
        have hxnorm : ‖(x.1 : Ambient d)‖ = 1 := by
          simp
        simp)⟩

  let boundaryMap : C(Sphere d, Sphere d) := r.comp incl

  obtain ⟨yDisk, hyDisk⟩ :
      ∃ y : SphereOddDegree.Disk d,
        ContinuousMap.Homotopic (ContinuousMap.id (SphereOddDegree.Disk d))
          (ContinuousMap.const (SphereOddDegree.Disk d) y) := by
    exact id_nullhomotopic (SphereOddDegree.Disk d)

  have hincl_null : ContinuousMap.Homotopic incl
      (ContinuousMap.const (Sphere d) yDisk) := by
    simpa using hyDisk.comp (ContinuousMap.Homotopic.refl incl)

  have hboundary_null : ContinuousMap.Homotopic boundaryMap
      (ContinuousMap.const (Sphere d) (r yDisk)) := by
    simpa [boundaryMap] using (ContinuousMap.Homotopic.refl r).comp hincl_null

  have hboundary_id : ContinuousMap.Homotopic boundaryMap
      (ContinuousMap.id (Sphere d)) := by
    have hcomb_ne : ∀ p : unitInterval × Sphere d,
        (1 - (p.1 : Real)) • F p.2.1 + (p.1 : Real) • p.2.1 ≠ 0 := by
      intro p hEq
      have ht1 : (p.1 : Real) ≤ 1 := p.1.2.2
      have hp_norm : ‖(p.2.1 : Ambient d)‖ = 1 := by
        simp
      have hout' : 0 < inner Real p.2.1 (F p.2.1) := hout p.2.1 hp_norm
      have hinner : 0 < inner Real p.2.1
          ((1 - (p.1 : Real)) • F p.2.1 + (p.1 : Real) • p.2.1) := by
        rw [inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hp_norm]
        norm_num
        have ht0 : 0 ≤ (p.1 : Real) := p.1.2.1
        by_cases ht : (p.1 : Real) = 1
        · rw [ht]
          norm_num
        · have hlt : (p.1 : Real) < 1 := lt_of_le_of_ne ht1 ht
          nlinarith
      rw [hEq, inner_zero_right] at hinner
      exact lt_irrefl 0 hinner

    let V : unitInterval × Sphere d → Ambient d := fun p =>
      (1 - (p.1 : Real)) • F p.2.1 + (p.1 : Real) • p.2.1
    have hV : Continuous V := by
      fun_prop
    let Hmap : C(unitInterval × Sphere d, Sphere d) :=
      radialNormalizeMap V hV hcomb_ne
    refine ⟨⟨Hmap, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      simp [Hmap, V, radialNormalizeMap, boundaryMap, incl, r,
        radialNormalize]
    · intro x
      apply Subtype.ext
      simp [Hmap, V, radialNormalizeMap, radialNormalize]

  let o : SphereOrientationPos := sphereOrientationPos_unconditional
  have hdeg_id : degreePos o hd boundaryMap = 1 := by
    rw [degreePos_homotopy o hd hboundary_id]
    exact degreePos_id o hd
  have hdeg_zero : degreePos o hd boundaryMap = 0 := by
    rw [degreePos_homotopy o hd hboundary_null]
    exact degreePos_const o hd _
  omega
end NRR.Topology
