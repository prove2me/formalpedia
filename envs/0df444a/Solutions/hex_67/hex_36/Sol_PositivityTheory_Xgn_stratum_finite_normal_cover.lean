-- Prove2me | solution 1 for PositivityTheory.Xgn.stratum_finite_normal_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:12.855146+00:00
-- url     : https://prove2.me/submissions/3d755a26-3d17-4199-a45a-d520d7c9aa9c

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_65.hex_31.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsPreimmersionToNormalization
import Theorems.hex_e7.hex_b5.Thm_PositivityTheory_Xgn_StratumOpenCover_isPreimmersion_toNormalization
import Theorems.hex_b5.hex_36.Thm_GlobalTheory_IsGenericPointHom_of_isPreimmersion
import Theorems.hex_d8.hex_9e.Thm_GlobalTheory_isFinite_fromNormalization_SpecMap_fromSpecStalk
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (Z : Scheme.{0}) [IsIntegral Z] (s : Z ⟶ Sp ℚ) [LocallyOfFiniteType s] [QuasiCompact s] (L : Type) [Field L] (z : Sp L ⟶ Z), GlobalTheory.IsGenericPointHom z → ∀ (L' : Type) [Field L'] [Algebra L L'] [FiniteDimensional L L'], ∃ (Z' : Scheme.{0}) (_ : IsIntegral Z') (π : Z' ⟶ Z) (j : Sp L' ⟶ Z'), IsFinite π ∧ Surjective π ∧ IsNormalScheme Z' ∧ GlobalTheory.IsGenericPointHom j ∧ j ≫ π = spMap (algebraMap L L') ≫ z := by
  intro Z _ s _ _ L _ z hz L' _ _ _
  obtain ⟨e, rfl⟩ := hz
  obtain ⟨χ, hχ⟩ := Spec.map_surjective e.hom
  have : IsIso (Spec.map χ) := hχ ▸ inferInstance
  have hχ' : IsIso χ := (isIso_SpecMap_iff).mp this |> (ConcreteCategory.isIso_iff_bijective χ).mpr
  let φ : Z.presheaf.stalk (genericPoint Z) ⟶ .of L' := χ ≫ CommRingCat.ofHom (algebraMap L L')
  have hφ : φ.hom.Finite :=
    RingHom.Finite.comp (RingHom.finite_algebraMap.mpr inferInstance)
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso χ).2)
  have hf : spMap (algebraMap L L') ≫ e.hom ≫ Z.fromSpecStalk (genericPoint Z) =
      Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z) := by
    rw [← hχ, Spec.map_comp, Category.assoc]
  rw [hf]
  have : CharZero L' := by
    obtain ⟨ρ, -⟩ := Spec.map_surjective (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z) ≫ s)
    exact charZero_of_injective_ringHom (R := ℚ) ρ.hom.injective
  have hfin := GlobalTheory.isFinite_fromNormalization_SpecMap_fromSpecStalk s (genericPoint Z) φ
    hφ.finiteType.essFiniteType
  have hpre := PositivityTheory.Xgn.StratumOpenCover.isPreimmersion_toNormalization Z φ hφ
  have hdom : IsDominant (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)) := by
    refine ⟨?_⟩
    have hx : (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)) (IsLocalRing.closedPoint L') =
        genericPoint Z := by
      have : Z.fromSpecStalk (genericPoint Z) (Spec.map φ (IsLocalRing.closedPoint L')) ∈
        Set.range (Z.fromSpecStalk (genericPoint Z)) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact (Specializes.antisymm this (genericPoint_specializes _)).eq
    refine Dense.mono (Set.singleton_subset_iff.mpr ⟨_, hx⟩) ?_
    exact dense_iff_closure_eq.mpr (genericPoint_spec Z)
  set f := Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]; exact hdom
  have : IsDominant f.fromNormalization := .of_comp f.toNormalization _
  refine ⟨f.normalization, inferInstance, f.fromNormalization, f.toNormalization, hfin,
    inferInstance, GlobalTheory.IsNormalScheme.pred _, GlobalTheory.IsGenericPointHom.of_isPreimmersion _,
    Scheme.Hom.toNormalization_fromNormalization _⟩
end PositivityTheory.Xgn
