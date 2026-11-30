-- Prove2me | solution 1 for GlobalTheory.range_subset_abLocus_of_goodReduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:32:07.10716+00:00
-- url     : https://prove2.me/submissions/493ba417-462e-48d2-8e20-b665c0712f67

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomDescendsToFgIntermediateField
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetAbelianLocusOfGoodReduction
import Theorems.hex_f2.hex_b8.Thm_GlobalTheory_GoodVal_exists_finset_factor
import Theorems.hex_56.hex_f8.Thm_GlobalTheory_GoodVal_exists_dvr_centre
import Theorems.hex_70.hex_41.Thm_GlobalTheory_GoodVal_exists_fg_isGrpPullback
import Theorems.hex_77.hex_a7.Thm_GlobalTheory_GoodVal_isSemiAbelian_pullback_of_range_subset
import Theorems.hex_9d.hex_14.Thm_GlobalTheory_GoodVal_exists_isGrpPullback_of_comp
import Theorems.hex_67.hex_da.Thm_GlobalTheory_GoodVal_exists_iso_of_comp_eq
import Theorems.hex_5e.hex_cb.Thm_GlobalTheory_GoodVal_range_subset_of_centre
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_GoodVal_abLocus_subset_of_extends
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_96.Thm_GlobalTheory_smooth_grpScheme_descends_to_fg_subring
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory
open GoodVal
set_option maxHeartbeats 800000
namespace GlobalTheory
theorem _root_.solution : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → ∀ (X : Scheme.{0}) (z : X ⟶ Sp ℤ) (G : Over X) [GrpObj G] (V C : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field C] [Algebra V C] [IsFractionRing V C] (y : Sp V ⟶ X) (𝒜 : Over (Sp V)) [GrpObj 𝒜] (A : Over (Sp C)) [GrpObj A] (φ₁ : A.left ⟶ 𝒜.left) (φ₂ : A.left ⟶ G.left), LocallyOfFiniteType z → IsSemiAbelian G → IsAbelianScheme 𝒜 → IsGrpPullback A 𝒜 (spMap (algebraMap V C)) φ₁ → IsGrpPullback A G (spMap (algebraMap V C) ≫ y) φ₂ → Set.range y ⊆ abLocus G := by
  intro hext X z G _ V C _ _ _ _ _ _ y 𝒜 _ A _ φ₁ φ₂ hz hG h𝒜 h₁ h₂
  obtain ⟨F, hF⟩ := exists_finset_factor z y
  have := h𝒜.comm
  have := h𝒜.proper
  have := h𝒜.geomConnected
  obtain ⟨R, A₀, _, _, φ, hFR, hR, _, _, _, hφ⟩ := GlobalTheory.smooth_grpScheme_descends_to_fg_subring V 𝒜 F h𝒜.smooth inferInstance inferInstance
  obtain ⟨y₀, rfl⟩ := hF R hFR
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  rintro _ ⟨P, rfl⟩
  let p : Ideal R := P.asIdeal.comap R.subtype
  have : p.IsPrime := Ideal.comap_isPrime _ _ (H := P.isPrime)
  have hinj : Function.Injective ((algebraMap V C).comp R.subtype) :=
    (IsFractionRing.injective V C).comp Subtype.val_injective
  by_cases hp : p = ⊥
  · have hpr : IsProper A.hom := MorphismProperty.of_isPullback (P := @IsProper) h₁.1 h𝒜.proper
    refine abLocusOne X G hG C _ (by rw [← h₂.1.isoPullback_inv_snd]; infer_instance) ⟨(⊥ : PrimeSpectrum C), ?_⟩
    change y₀ (spMap R.subtype (spMap (algebraMap V C) (⊥ : PrimeSpectrum C))) = y₀ (spMap R.subtype P)
    refine congrArg y₀ ?_
    exact PrimeSpectrum.ext ((Ideal.comap_comap _ _).trans ((Ideal.comap_bot_of_injective _ hinj).trans hp.symm))
  let K := FractionRing R
  letI : Algebra K C := (IsFractionRing.lift hinj).toAlgebra
  have hc : spMap (algebraMap K C) ≫ spMap (algebraMap R K) = spMap (algebraMap V C) ≫ spMap R.subtype := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hinj r
  obtain ⟨ψ₁, k₁⟩ := exists_isGrpPullback_of_comp A₀ (spMap (algebraMap R K)) _ ((h₁.comp hφ).congr hc.symm rfl)
  obtain ⟨ψ₂, k₂⟩ := exists_isGrpPullback_of_comp G (spMap (algebraMap R K) ≫ y₀) (spMap (algebraMap K C))
    (h₂.congr (by rw [← Category.assoc, ← hc, Category.assoc]) rfl)
  have := hG.smooth
  have : LocallyOfFiniteType ((Over.pullback (spMap (algebraMap R K))).obj A₀).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  have : QuasiCompact ((Over.pullback (spMap (algebraMap R K))).obj A₀).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have : IsSeparated ((Over.pullback (spMap (algebraMap R K))).obj A₀).hom :=
    inferInstanceAs (IsSeparated (pullback.snd _ _))
  have : LocallyOfFiniteType ((Over.pullback (spMap (algebraMap R K) ≫ y₀)).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  obtain ⟨L, e, hL, he⟩ := exists_fg_isGrpPullback _ _ k₁ k₂
  have : Algebra.EssFiniteType K L := IntermediateField.essFiniteType_iff.2 hL
  obtain ⟨T, _, g, hg, hgp⟩ := exists_dvr_centre (K := K) (L := L) p hp
  have hc' : spMap (algebraMap T L) ≫ spMap g = spMap (algebraMap K L) ≫ spMap (algebraMap R K) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hg
  have hginj : Function.Injective g := by
    refine Function.Injective.of_comp (f := algebraMap T L) ?_
    rw [← RingHom.coe_comp, hg]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hcl : spMap g (IsLocalRing.closedPoint T) = spMap R.subtype P := PrimeSpectrum.ext hgp
  obtain ⟨hB, hB'⟩ := isSemiAbelian_pullback_of_range_subset A₀ hφ.1 (spMap g) (range_subset_of_centre R hginj P hcl)
  have hH := IsSemiAbelian.pullback (spMap g ≫ y₀) G hG
  obtain ⟨a, ha⟩ := exists_iso_of_comp_eq A₀ hc'.symm
  obtain ⟨b, hb⟩ := exists_iso_of_comp_eq G (k := spMap g ≫ y₀) (l := spMap (algebraMap T L))
    (g := spMap (algebraMap R K) ≫ y₀) (j := spMap (algebraMap K L)) (by rw [← Category.assoc, hc', Category.assoc])
  have hE : IsMonHom (a ≪≫ e ≪≫ b).hom := inferInstanceAs (IsMonHom (a.hom ≫ e.hom ≫ b.hom))
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := hext T L _ _ hB hH (a ≪≫ e ≪≫ b).hom hE
  obtain ⟨Ψ, ⟨-, hΨ⟩, -⟩ := hext T L _ _ hH hB (a ≪≫ e ≪≫ b).inv inferInstance
  have hx := (abLocus_pullback abLocusOne hG (isGrpPullback_pullback G (spMap g ≫ y₀)).1
    (IsLocalRing.closedPoint T)).2 (abLocus_subset_of_extends hB hH _ Φ Ψ hΦ hΨ (hB' _))
  change y₀ (spMap g (IsLocalRing.closedPoint T)) ∈ abLocus G at hx
  rw [hcl] at hx
  exact hx
end GlobalTheory
