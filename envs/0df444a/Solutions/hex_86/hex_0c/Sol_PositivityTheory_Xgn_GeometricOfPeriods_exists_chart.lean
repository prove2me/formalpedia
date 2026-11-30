-- Prove2me | solution 1 for PositivityTheory.Xgn.GeometricOfPeriods.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:31:03.442146+00:00
-- url     : https://prove2.me/submissions/7b955a64-0211-4be1-bdda-94c5e16e268d

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_28.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SameCompOfIsHolTo
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_4d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LocallyQuasiFiniteSpMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GeometricOfPeriods
namespace PositivityTheory.Xgn.GeometricOfPeriods
theorem _root_.solution {X : Scheme.{0}} [GlobalTheory.IsNormalScheme X] [IsLocallyNoetherian X] {Ω : Type} [Field Ω]
    (ξ : Sp Ω ⟶ X) (h : Function.Surjective (Scheme.stalkClosedPointTo ξ).hom)
    (hgen : ∀ w : X, w ⤳ genPt ξ → w = genPt ξ) (x : Ω) :
    ∃ (R : Type) (_ : CommRing R) (i : Sp R ⟶ X) (φ : R →+* Ω), IsOpenImmersion i ∧ Function.Injective φ ∧
      spMap φ ≫ i = ξ ∧ x ∈ Set.range φ ∧ ∀ z, genPt ξ ⤳ i z := by
  have hg := (isIrreducible_irreducibleComponent (x := genPt ξ)).isGenericPoint_genericPoint
    isClosed_irreducibleComponent
  rw [hgen _ (hg.specializes mem_irreducibleComponent)] at hg
  have ho : IsOpen (irreducibleComponent (genPt ξ)) :=
    GlobalTheory.IsNormalScheme.isOpen_of_mem_irreducibleComponents (irreducibleComponent_mem_irreducibleComponents _)
  obtain ⟨s, hs⟩ := h x
  obtain ⟨V, hV, f, hf⟩ := X.presheaf.germ_exist (x := genPt ξ) s
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset (x := genPt ξ)
    (U := V ⊓ ⟨_, ho⟩) ⟨hV, mem_irreducibleComponent⟩
  have hWV : W ≤ V := fun z hz => (hWle hz).1
  let φ : Γ(X, W) ⟶ CommRingCat.of Ω := X.presheaf.germ W (genPt ξ) hxW ≫ Scheme.stalkClosedPointTo ξ
  have hcomp : Spec.map φ ≫ hW.fromSpec = ξ := by
    have e1 : Spec.map φ = Spec.map (Scheme.stalkClosedPointTo ξ) ≫ Spec.map (X.presheaf.germ W (genPt ξ) hxW) :=
      Spec.map_comp _ _
    have e2 : Spec.map (X.presheaf.germ W (genPt ξ) hxW) ≫ hW.fromSpec = X.fromSpecStalk (genPt ξ) :=
      hW.fromSpecStalk_eq_fromSpecStalk hxW
    exact ((e1 =≫ hW.fromSpec).trans ((Category.assoc _ _ _).trans (_ ≫= e2))).trans
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ)
  have hsp : ∀ z, genPt ξ ⤳ hW.fromSpec z := fun z => by
    have : hW.fromSpec z ∈ (W : Set X) := by rw [← hW.range_fromSpec]; exact ⟨z, rfl⟩
    exact hg.specializes (hWle this).2
  refine ⟨Γ(X, W), inferInstance, hW.fromSpec, φ.hom, inferInstanceAs (IsOpenImmersion hW.fromSpec), ?_, hcomp,
    ⟨X.presheaf.map (homOfLE hWV).op f, ?_⟩, hsp⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    apply IsNilpotent.eq_zero
    rw [nilpotent_iff_mem_prime]
    intro J hJ
    have h1 := hsp (⟨J, hJ⟩ : PrimeSpectrum Γ(X, W))
    have h2 : genPt ξ = hW.fromSpec (Spec.map φ (IsLocalRing.closedPoint Ω)) :=
      (congrArg genPt hcomp).symm.trans (Scheme.Hom.comp_apply _ _ _)
    rw [h2] at h1
    have h3 := (PrimeSpectrum.le_iff_specializes _ _).mpr
      (hW.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp h1)
    apply h3
    change φ.hom a ∈ (IsLocalRing.closedPoint Ω).asIdeal
    rw [ha]; exact Ideal.zero_mem _
  · rw [← hs, ← hf]
    exact congrArg (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ_res_apply (homOfLE hWV) _ hxW f)
end PositivityTheory.Xgn.GeometricOfPeriods
