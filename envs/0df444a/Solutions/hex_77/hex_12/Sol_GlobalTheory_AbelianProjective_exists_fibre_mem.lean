-- Prove2me | solution 1 for GlobalTheory.AbelianProjective.exists_fibre_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:36.189145+00:00
-- url     : https://prove2.me/submissions/fd85810f-9d4a-4613-a126-1ee8204674bf

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_78.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecNonzeroLocusEqOfIsAffineOpenOfFactorial
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Definitions.hex_f2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinFlatChartOfOpenImmersion
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_AbelianProjective_isPullback_slice
import Theorems.hex_90.hex_60.Thm_GlobalTheory_AbelianProjective_isIso_transl_right
import Theorems.hex_18.hex_08.Thm_GlobalTheory_AbelianProjective_eq_genericPoint
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianProjective
variable {K : Type} [Field K] {W V B : Over (Spec (CommRingCat.of K))}
variable [GrpObj B]
namespace GlobalTheory.AbelianProjective
theorem _root_.solution [IsAlgClosed K] [IsIntegral B.left] [IsIntegral W.left] [LocallyOfFiniteType W.hom]
    (π : W ⟶ V) [IsFinite π.left] (a : W ⟶ B) [IsOpenImmersion a.left] (U : B.left.Opens)
    (hU : (U : Set B.left).Nonempty) (O : (V ⊗ B).left.Opens)
    (hO : ∀ x, (∀ z, (π ▷ B).left z = x → z ∈ ((fst W B ≫ a) * snd W B).left ⁻¹ᵁ U) → x ∈ O)
    (y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ B) :
    ∃ w : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ W,
      ∀ p, y.left p ∈ (lift (toUnit B ≫ w ≫ π) (𝟙 B)).left ⁻¹ᵁ O := by
  have hg : genericPoint W.left ∈ (π ≫ lift (𝟙 V) (toUnit V ≫ y)).left ⁻¹ᵁ O := by
    refine hO _ fun z hz => ?_
    obtain ⟨w', rfl, hw'⟩ := Scheme.exists_preimage_of_isPullback (isPullback_slice π y)
      z (π.left (genericPoint W.left)) (by rw [hz, Over.comp_left, Scheme.Hom.comp_apply])
    obtain rfl := eq_genericPoint π.left w' hw'
    have e : lift (𝟙 W) (toUnit W ≫ y) ≫ ((fst W B ≫ a) * snd W B) = a ≫ (𝟙 B * (toUnit B ≫ y)) := by
      simp [MonObj.comp_mul, ← Category.assoc]
    have := isIso_transl_right y
    have : IsIso (𝟙 B * (toUnit B ≫ y)).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (𝟙 B * (toUnit B ≫ y))))
    change ((lift (𝟙 W) (toUnit W ≫ y)).left ≫ ((fst W B ≫ a) * snd W B).left) _ ∈ U
    rw [← Over.comp_left, e, Over.comp_left, genericPoint_eq_of_isOpenImmersion]
    exact ((genericPoint_spec B.left).mem_open_set_iff U.isOpen).2 (by simpa using hU)
  obtain ⟨w, hw⟩ := exists_point W (Z := ((π ≫ lift (𝟙 V) (toUnit V ≫ y)).left ⁻¹ᵁ O : W.left.Opens))
    (TopologicalSpace.Opens.isOpen _).isLocallyClosed ⟨_, hg⟩
  refine ⟨w, fun p => ?_⟩
  have e : y ≫ lift (toUnit B ≫ w ≫ π) (𝟙 B) = w ≫ π ≫ lift (𝟙 V) (toUnit V ≫ y) := by
    ext1
    · simp [← Category.assoc]
    · simp [← Category.assoc]
  have h := hw p
  change (y.left ≫ (lift (toUnit B ≫ w ≫ π) (𝟙 B)).left) p ∈ O
  rw [← Over.comp_left, e, Over.comp_left]
  exact h
end GlobalTheory.AbelianProjective
