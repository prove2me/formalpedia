-- Prove2me | solution 1 for CoverDenseAlt.PtExt.local_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:56:37.644201+00:00
-- url     : https://prove2.me/submissions/d926934c-6bee-4bbb-b2de-dfe4090d689f

import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Definitions.hex_65.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModelStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_fa.hex_4d.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsIntegralPointWithCoordinates
import Theorems.hex_fb.hex_96.Thm_CoverDenseAlt_PtExt_valRing
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt
open CoverDenseAlt.PtExt
variable {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
namespace CoverDenseAlt.PtExt
theorem _root_.solution {Y : Scheme.{0}} (s : Y ⟶ Spec (CommRingCat.of ℤ)) [IsProper s] (zL : Sp L ⟶ Y) (x : Sp R) :
    ∃ (W : (Sp R).Opens) (h : W.toScheme ⟶ Y), x ∈ W ∧
      ∀ u : Sp L ⟶ W.toScheme, u ≫ W.ι = spMap (algebraMap R L) → u ≫ h = zL := by
  have : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
  let T := Localization.AtPrime x.asIdeal
  have hu : ∀ y : x.asIdeal.primeCompl, IsUnit (algebraMap R L y) := fun y => by
    refine IsUnit.mk0 _ fun h0 => y.2 ?_
    have : (y : R) = 0 := IsFractionRing.injective R L (by rw [h0, map_zero])
    rw [this]
    exact x.asIdeal.zero_mem
  let : Algebra T L := (IsLocalization.lift (S := T) hu).toAlgebra
  have : IsScalarTower R T L := IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.lift_eq hu r).symm
  have : IsFractionRing T L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization x.asIdeal.primeCompl T L
  have : ValuationRing T := valRing x.asIdeal
  have hE : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed s) :
      (ValuativeCriterion.Existence ⊓ @QuasiCompact) s).1
  obtain ⟨⟨l⟩⟩ := hE
    { R := T, K := L, i₁ := zL, i₂ := specZIsTerminal.from _, commSq := ⟨specZIsTerminal.hom_ext _ _⟩ }
  have hl : spMap (algebraMap T L) ≫ l.l = zL := l.fac_left
  let e := Spec.stalkIso (CommRingCat.of R) x
  obtain ⟨U, hxU, f, h₁, -⟩ := spread_out_of_isGermInjective' (specZIsTerminal.from (Sp R)) s
    (x := x) (Spec.map e.inv ≫ l.l) (specZIsTerminal.hom_ext _ _)
  refine ⟨U, f, hxU, fun u hu' => ?_⟩
  have e1 : u = spMap (algebraMap T L) ≫ Spec.map e.hom ≫ U.fromSpecStalkOfMem x hxU := by
    rw [← cancel_mono U.ι, hu', Category.assoc, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Spec.fromSpecStalk_eq, ← Spec.algebraMap_stalkIso_inv, ← Spec.map_comp, ← Spec.map_comp]
    have h2 : (CommRingCat.ofHom (algebraMap R T) ≫ e.inv) ≫ e.hom = CommRingCat.ofHom (algebraMap R T) := by
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    refine congrArg Spec.map (Eq.symm ((congrArg (· ≫ CommRingCat.ofHom (algebraMap T L)) h2).trans ?_))
    ext r
    exact (IsScalarTower.algebraMap_apply R T L r).symm
  rw [e1, Category.assoc, Category.assoc, ← h₁, ← Spec.map_comp_assoc e.inv, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp, hl]
end CoverDenseAlt.PtExt
