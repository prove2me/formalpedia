-- Prove2me | solution 1 for GlobalTheory.ThetaCrit.subsingleton_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:29:05.878621+00:00
-- url     : https://prove2.me/submissions/d558b5c9-f96a-4667-a0fb-16e2d84928de

import Mathlib
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCosetStatement
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_8a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoUniformisationsOfIsoDegenerationDataStatement
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegDataIsPullDeg
import Definitions.hex_22.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatementsStatement
import Definitions.hex_fe.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelEndomorphismsSpreadOverBasicOpen
import Definitions.hex_8a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeHomExtendsDedekindOfIsGrpPullbackAl
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianHomExtensionOfLawsStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SmoothOfRelativeDimensionOfFibre
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_bb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodReductionOfThetaPointUnits
import Theorems.hex_d2.hex_3d.Thm_GlobalTheory_ThetaCrit_isThetaPt_of_normalised
import Theorems.hex_f7.hex_81.Thm_GlobalTheory_ThetaCrit_subsingleton_of_divisible
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_e6.hex_cf.Thm_GlobalTheory_DenseBasis_comp_linComb
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d4.hex_cc.Thm_GlobalTheory_T_thetaConstants_unique_up_to_unit
import Theorems.hex_f7.hex_9f.Thm_GlobalTheory_T_theta_constant_valuations_units_every_coset
import Theorems.hex_b1.hex_60.Thm_GlobalTheory_T_uniformization_laws_and_expansion_statements
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_ThetaCoord_lab_nsmul
import Theorems.hex_cf.hex_6e.Thm_GlobalTheory_ThetaCoord_lab_pow
import Theorems.hex_0b.hex_f0.Thm_GlobalTheory_ThetaPtUp_lab_pow
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_a4.hex_9d.Thm_GlobalTheory_TorusExt_qkAdd_qkAdd
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_UT_EvalZero_value_at_origin
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_af.hex_6c.Thm_GlobalTheory_UT_exists_prim_generator
import Theorems.hex_b5.hex_29.Thm_GlobalTheory_UT_gt_onto_divisible_kernel
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_cf.hex_63.Thm_GlobalTheory_VVRank_comp_linComb
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_ad.hex_ef.Thm_GlobalTheory_adic_base_embeds_valuation_algebraic_closure
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_existsUnique_thetaConst
import Theorems.hex_eb.hex_01.Thm_GlobalTheory_hasTh_baseChange
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_fe.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_unit
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ThetaCrit
attribute [local instance] TorusExt.gtGroup
namespace GlobalTheory.ThetaCrit
theorem _root_.solution (h₁ : Out.Laws) (h₂ : Out.Laws2) (hT : GlobalTheory.ZH.UTorsSt) {o : Type} [CommRing o]
    {g n j : ℕ} {J : Type} {b : TBase o ((n ^ j) ^ 2)} (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] (hc : IsAdicComplete (IsLocalRing.maximalIdeal W) W) {s : Sp (FractionRing W) ⟶ Sp o}
    (t : TObj g ((n ^ j) ^ 2) J b s) (G : Over (Sp W)) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G)
    (D : Out.DegData W (IsLocalRing.maximalIdeal W)) (U : Out.Unif (IsLocalRing.maximalIdeal W) D t.pol G)
    (hn : 2 ≤ n) (ho : Odd n) (hj : 2 ≤ j) (hu : IsUnit ((n ^ j : ℕ) : W)) (v : Ix g ((n ^ j) ^ 2) → W)
    (hv : t.HasTh (𝟙 _) (fun a => algebraMap W (FractionRing W) (v a)))
    (hC : Coset n (n ^ j) v (IsLocalRing.maximalIdeal W)) : Subsingleton D.toPre.X := by
  obtain ⟨hL, k₁, k₂, k₃, k₄⟩ := GlobalTheory.T.uniformization_laws_and_expansion_statements
  have hA : Out.AdmBase W (IsLocalRing.maximalIdeal W) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  choose Q hQ using DVR.QForm.exists_QVal hϖ D
  let F := AlgebraicClosure (FractionRing W)
  obtain ⟨ν, hν⟩ := GlobalTheory.adic_base_embeds_valuation_algebraic_closure.2 W ϖ hϖ
  obtain ⟨ρ, hρ⟩ := t.pol.rigid
  obtain ⟨w₀, hw⟩ := (GlobalTheory.UT.EvalZero.value_at_origin hL W _ hA D t.pol G hG U F).2.1 ρ hρ
  obtain ⟨th, ϑ, hE, hP, hth⟩ := GlobalTheory.UT.exists_prim_generator hL k₁ k₂ k₃ k₄ W hc ϖ hϖ D Q hQ F ν hν t.pol G hG U w₀ hw.1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd : n ^ (i + 1) / n = n ^ i := by rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
  have hm : Odd (n ^ (i + 1)) := ho.pow
  have hM : 1 ≤ (n ^ (i + 1)) ^ 2 := pow_pos hm.pos 2
  haveI : NeZero ((n ^ (i + 1)) ^ 2) := ⟨by omega⟩
  haveI := t.ab.comm
  obtain ⟨ua₁, ua₂⟩ := GlobalTheory.T.theta_constant_valuations_units_every_coset hL k₁ k₂ k₃ k₄ W hc ϖ hϖ D Q hQ F ν hν t.pol G hG U w₀ ρ hw th ϑ hE hP _ hm hu
  obtain ⟨f, f₁, f₂, -, f₄, -⟩ := hT W hc t.pol G D U F _ hM
  let z : Out.TFK (R := W) F ⟶ Out.baseOver (Sp (FractionRing W)) :=
    Over.homMk (spMap (algebraMap (FractionRing W) F)) (Category.comp_id _)
  let pt : Fin (2 * g) → (Out.TFK (R := W) F ⟶ t.A) := fun l => z ≫ t.pt l
  have hpt : ∀ l, pt l ^ ((n ^ (i + 1)) ^ 2) = 1 := fun l => by
    rw [← MonObj.comp_pow, t.torsion, MonObj.comp_one]
  let x : Ix g ((n ^ (i + 1)) ^ 2) → (Out.TFK (R := W) F ⟶ t.A) := fun a => ThetaCoord.lab pt a
  have hx : (fun a => z ≫ t.lab a) = x := funext fun a => VVRank.comp_linComb z _ _
  have onto : ∀ y : Out.TFK (R := W) F ⟶ t.A, y ^ ((n ^ (i + 1)) ^ 2) = 1 → ∃ a, x a = y := fun y hy =>
    (t.bij F _ y hy).exists
  have uq := fun a => GlobalTheory.existsUnique_thetaConst hL W t.pol F ρ hρ _ hm th (x a) (ThetaCoord.lab_pow hpt a)
  choose q hq hq' using uq
  have hF : ((n ^ (i + 1) : ℕ) : F) ≠ 0 := by
    have := (hu.map (algebraMap W (FractionRing W))).map (algebraMap (FractionRing W) F)
    rw [map_natCast, map_natCast] at this
    exact this.ne_zero
  have hc₁ : t.HasTh (spMap (algebraMap (FractionRing W) F)) (fun a => (q a).2) := by
    have := isThetaPt_of_normalised h₁.globalFns t.pol hρ hm hF hth 0 x (fun a => (q a).2) fun a => ⟨_, hq a⟩
    rw [← hx] at this
    exact this
  have hc₂ := GlobalTheory.hasTh_baseChange h₂ o g _ J b _ s t _ F (algebraMap (FractionRing W) F) _ _ hv
  rw [Category.comp_id] at hc₂
  have unit : ∀ a, v a ∉ IsLocalRing.maximalIdeal W →
      ν (algebraMap (FractionRing W) F (algebraMap W (FractionRing W) (v a))) = 0 := fun a ha => by
    obtain ⟨y, hy⟩ : IsUnit (v a) := by_contra ha
    rw [← hy]; exact DVR.GC.v_alg_unit hν y
  obtain ⟨c₀, hc₀⟩ := hC 0
  obtain ⟨u, hu'⟩ := GlobalTheory.T.thetaConstants_unique_up_to_unit h₁ h₂ o g _ J b _ s t F _ _ _ hc₂ hc₁
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨_, rfl⟩)
      (((by_contra hc₀ : IsUnit _).map (algebraMap W (FractionRing W))).map (algebraMap (FractionRing W) F)))
  have tors : ∀ p, f p ^ ((n ^ (i + 1)) ^ 2) = 1 := fun p => ((f₁ p _).2 rfl w₀ hw.1).1
  have hB := D.tau_bimult
  have u₀ : ν u = 0 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨p', x', σ, c, -, hp', -, hx', h0⟩ := ua₂ n hn (dvd_pow_self n (by omega)) (TorusExt.qkZero hB F _) _ rfl
        ((f₁ _ _).2 rfl)
      obtain ⟨a, rfl⟩ := onto x' (hp' w₀ hw.1).1
      have e : c = (q a).2 := congrArg Prod.snd (hq' a (σ, c) hx')
      rw [e, hu' a, ν.map_mul] at h0
      exact (le_add_of_nonneg_right (DVR.GC.v_alg_nonneg hϖ hν _)).trans h0.le
    · obtain ⟨p, hp⟩ := f₂ _ (ThetaCoord.lab_pow hpt (0 + (n ^ (i + 1) / n) • c₀))
      have := (ua₁ p _ _ _ ((f₁ _ _).2 hp.symm) (hq _)).1 0 fun χ => div_nonneg (by
        rcases eq_or_ne (n ^ (i + 1) • χ + p.y) 0 with h | h
        · rw [h, DVR.QForm.Q_zero hϖ D hQ]; simp
        · exact_mod_cast zero_le_one.trans (DVR.QForm.Q_pos hϖ D hQ h)) (Nat.cast_nonneg _)
      rwa [hu', ν.map_mul, unit _ hc₀, add_zero] at this
  have comb : ∀ (d : ℕ) (p p' : Out.QkPt D.toPre F ((n ^ (i + 1)) ^ 2)),
      ∃ r, f r = f p * f p' ^ d ∧ r.y = p.y + d • p'.y := fun d p p' => by
    induction d with
    | zero => exact ⟨p, by rw [pow_zero, _root_.mul_one], by rw [zero_smul, add_zero]⟩
    | succ d ih =>
      obtain ⟨r, r₁, r₂⟩ := ih
      refine ⟨TorusExt.qkAdd hB r p', ?_, ?_⟩
      · rw [f₄ _ _ _ (TorusExt.qkAdd_qkAdd hB r p'), r₁, pow_succ (f p'), _root_.mul_assoc]
      · show r.y + p'.y = _
        rw [r₂, succ_nsmul, add_assoc]
  refine subsingleton_of_divisible (d := n ^ i) (hn.trans (Nat.le_self_pow (by omega) n)) fun χ => ?_
  obtain ⟨g₀, hg₀⟩ := (GlobalTheory.UT.gt_onto_divisible_kernel hL W _ hA D F).2.1 _ hM (TorusExt.iota hB F χ)
  let p := TorusExt.qkMk hB χ g₀ ((TorusExt.isNsmul_iff_eq _ _ _).1 hg₀).symm
  obtain ⟨a, ha⟩ := onto _ (tors p)
  obtain ⟨c, hc'⟩ := hC a
  obtain ⟨p', hp'⟩ := f₂ _ (ThetaCoord.lab_pow hpt c)
  obtain ⟨r, r₁, r₂⟩ := comb (n ^ (i + 1) / n) p p'
  have e : x (a + (n ^ (i + 1) / n) • c) = f r := by
    rw [r₁, hp', ← ha]
    exact (ThetaCoord.lab_add hpt _ _).trans (congrArg _ (ThetaCoord.lab_nsmul hpt _ _))
  obtain ⟨y, hy⟩ := (ua₁ r _ _ _ ((f₁ _ _).2 e) (hq _)).2 (by rw [hu', ν.map_mul, unit _ hc', u₀, add_zero])
  refine ⟨n • y - p'.y, ?_⟩
  rw [smul_sub, ← mul_smul, ← pow_succ, ← hy, r₂, hd]
  exact (add_sub_cancel_right _ _).symm
end GlobalTheory.ThetaCrit
