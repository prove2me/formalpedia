-- Prove2me | solution 1 for GlobalTheory.UnitTheta.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:11.755893+00:00
-- url     : https://prove2.me/submissions/56b92280-d8eb-4dc3-b148-338406a9867e

import Mathlib
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVectorStatement
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScalingStatement
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGeneratorStatement
import Definitions.hex_c5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSectionStatement
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasisStatement
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSectionNonzeroLocusSpecialFibreIffStatement
import Definitions.hex_73.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSectionStatement
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialFibreProjectionAbelianPartStatement
import Definitions.hex_55.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PointDescendsToValuationRingStatement
import Definitions.hex_0c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionLiftSpecialFibreOfGenericRationalStatement
import Definitions.hex_62.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelTorsionRationalOverFractionFieldStatement
import Definitions.hex_0f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelOfPowEqOneStatement
import Definitions.hex_d3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointExtendsTorsionPointMulStatement
import Definitions.hex_22.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureEqKerOfMeetsTorsionCosetsStatement
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsion
import Theorems.hex_6b.hex_b1.Thm_GlobalTheory_UnitTheta_exists_section
import Theorems.hex_71.hex_e5.Thm_GlobalTheory_UnitTheta_exists_translate
import Theorems.hex_18.hex_da.Thm_GlobalTheory_UnitTheta_isUnit_level
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_d8.Thm_GlobalTheory_T_exists_torsion_lift_specialFibre_of_generic_rational
import Theorems.hex_82.hex_25.Thm_GlobalTheory_T_modelPointExtendsTorsionPoint_mul
import Theorems.hex_76.hex_66.Thm_GlobalTheory_T_thetaModel_torsion_rational_over_fractionField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_ec.hex_fc.Thm_GlobalTheory_UnitTheta_integral_iff
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_98.hex_7e.Thm_GlobalTheory_ZH_TestVal_isUnit_level
import Theorems.hex_71.hex_7d.Thm_P2M_GlobalTheory_T_exists_label_of_pow_eq_one__dacee5236c3c
import Theorems.hex_0e.hex_fa.Thm_P2M_GlobalTheory_T_point_descends_to_valuationRing__c346dfe7d22e
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnitTheta
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.UnitTheta
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) (u : ρ.UTest p y₀) (hy : ∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (hd : n ∣ S.r * S.N) : ∃ c : ℝ, 0 < c ∧ ∀ a, u.Integral a →
      ‖y₀ ⟨S.th a, S.th_mem a⟩‖ ≤ c ∧ ∃ b, n • b = 0 ∧ ‖y₀ ⟨S.th (a + b), S.th_mem (a + b)⟩‖ = c := by
  obtain ⟨ϑ, c, hc, hϑ, H⟩ := exists_section hL₂ u
  refine ⟨c, hc, fun a ha => ?_⟩
  obtain ⟨h, hh⟩ := (integral_iff u a).1 ha
  refine ⟨(H a h hh).1, ?_⟩
  have := u.U.smooth
  have := u.U.separated
  have hu : IsUnit (n : u.V) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) (isUnit_level u hy)
  let κ := AlgebraicClosure (IsLocalRing.ResidueField u.V)
  let f : u.V →+* κ := (algebraMap (IsLocalRing.ResidueField u.V) κ).comp (IsLocalRing.residue u.V)
  have hf : IsLocalHom f := inferInstance
  let r : Over.mk (spMap f) ⟶ baseOver (Sp u.V) := Over.homMk (spMap f) (Category.comp_id _)
  obtain ⟨x, hx, hx'⟩ := exists_translate hL u.U ϑ hϑ f hf hn
    (by rw [← map_natCast f]; exact (hu.map f).ne_zero) (r ≫ h)
  obtain ⟨h', e₁, e₂⟩ := GlobalTheory.T.exists_torsion_lift_specialFibre_of_generic_rational GlobalTheory.T.point_descends_to_valuationRing' hL.unramExt u.V u.complete u.G (PadicAlgCl p) _ n hu
    (GlobalTheory.T.thetaModel_torsion_rational_over_fractionField o Ω S ρ p y₀ u n hd) κ f hf x hx
  obtain ⟨b, hb, hb'⟩ := GlobalTheory.T.exists_label_of_pow_eq_one' o Ω S ρ p y₀ u n hd h' e₁
  refine ⟨b, hb, (H _ _ (GlobalTheory.T.modelPointExtendsTorsionPoint_mul o Ω S ρ p y₀ u a b h h' hh hb')).2 ?_⟩
  obtain rfl : r ≫ h' = x := Over.OverMorphism.ext e₂
  rw [← MonObj.comp_mul] at hx'
  rw [← IsLocalRing.comap_closedPoint f]
  exact hx'
end GlobalTheory.UnitTheta
