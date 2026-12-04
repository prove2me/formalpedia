-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.comap_derivIdealSheafIterate_le_exceptionalIdeal_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:02:57.992212+00:00
-- url     : https://prove2.me/submissions/5ea93923-596a-4aeb-8765-981a40d65812

import Mathlib
import Definitions.hex_0b.hex_87.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupIsoOffCenter
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_c0.hex_b9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_AffineSpaceCoordinateBlowup
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_dd.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativesInBlowupCharts
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_46.hex_0c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafSmoothPullback
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_1b.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_BlowupDerivativeIdealBound
import Theorems.hex_d6.hex_79.Thm_FunctorialResolution_EmbeddedResolution_le_of_forall_exists_affineOpen
import Theorems.hex_a3.hex_24.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_pow_mul_le
import Theorems.hex_c7.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_exists_affineOpen_comap_derivIdealSheafIterate_eq
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
import Theorems.hex_e8.hex_b8.Thm_AlgebraicGeometry_Scheme_IdealSheafData_map_appLE_le_comap_ideal
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_5e.hex_4c.Thm_FunctorialResolution_Blowup_blowupIsIsoOffCenter
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_11.hex_3c.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_exceptionalIdeal
import Theorems.hex_25.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_algebra_formallyEtale
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_49.hex_91.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coord_restrict
import Theorems.hex_ba.hex_47.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_etaleCoordinates_coord
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_c4.hex_55.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_isScalarTower
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_e6.hex_01.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_map_derivIdealIterate_le_span_pow_mul
import Theorems.hex_f9.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_exists_etaleChart
import Theorems.hex_74.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_InStrictNormalCrossingPositionAt_exists_etaleChart
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_22.hex_14.Thm_FunctorialResolution_EmbeddedResolution_coord_mem_nonZeroDivisors
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_f0.hex_2a.Thm_FunctorialResolution_EmbeddedResolution_down_mem_of_mem_uliftFinset
import Theorems.hex_93.hex_6c.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_pow_mul_controlledTransform
import Theorems.hex_d1.hex_d7.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart
import Theorems.hex_9d.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_3e.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_sectionsAlgebraMap_appLE_apply
import Theorems.hex_03.hex_86.Thm_FunctorialResolution_EmbeddedResolution_smooth_comp_of_isBlowupAlongIdealSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.idealSheafColon_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace FunctorialResolution.EmbeddedResolution
private theorem exists_affineOpen_le {X : Scheme.{u}} (x : ↥X) (W : X.Opens)
    (hx : x ∈ W) : ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨U, hU⟩, hxU, hUW⟩
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hZ : HasStrictNormalCrossingsWith p Z E) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) (hj : j ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hZ hπ
    (derivIdealSheafIterate k p j I).comap π ≤
      Blowup.exceptionalIdeal π Z ^ (m - j) *
        derivIdealSheafIterate k (π ≫ p) j (controlledTransform π Z I m hπ hI) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hZ hπ
  refine le_of_forall_exists_affineOpen ?_
  intro x
  by_cases hxs : π.base x ∈ Z.support
  · obtain ⟨U, hxU, n, c, a, S, -, -, -, hZU⟩ := hZ.exists_etaleChart hxs
    obtain ⟨U₀, hxU0, hU0U⟩ := exists_affineOpen_le (π.base x) U hxU
    have hle : (U₀ : X.Opens) ≤ U := hU0U
    set c₀ := c.restrict hle with hc₀
    have hZU₀ : restrictIdeal Z (U₀ : X.Opens) = c₀.coordIdeal S := by
      rw [hc₀]
      exact restrictIdeal_eq_restrict_coordIdeal_of_le hle c Z S hZU
    have hx' : x ∈ π ⁻¹ᵁ (U₀ : X.Opens) := hxU0
    obtain ⟨s, hs, hxB⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c₀ S hπ hZU₀ x hx'
    set Bc := blowupChartOfIsBlowup π c₀ S hπ hZU₀ s hs with hBc
    obtain ⟨V, hxV, hVle⟩ := exists_affineOpen_le x Bc.domain hxB
    refine ⟨V, hxV, ?_⟩
    have hVdom : (V : X₁.Opens) ≤ Bc.domain := hVle
    have hVU : (V : X₁.Opens) ≤ π ⁻¹ᵁ (U₀ : X.Opens) := le_trans hVdom Bc.domain_le
    set cV := Bc.chart.restrict hVdom with hcV
    have hcoordres : ∀ i : Fin n,
        cV.coord i = (X₁.presheaf.map (homOfLE hVdom).op).hom (Bc.chart.coord i) := by
      intro i
      rw [hcV]
      exact EtaleChart.coord_restrict Bc.chart hVdom i
    have hE : (Blowup.exceptionalIdeal π Z).ideal V = Ideal.span {cV.coord s} := by
      have h1 : restrictIdeal (Blowup.exceptionalIdeal π Z) (V : X₁.Opens) = cV.coordIdeal {s} := by
        rw [hcV]
        exact restrictIdeal_eq_restrict_coordIdeal_of_le hVdom Bc.chart (Blowup.exceptionalIdeal π Z) {s}
          (Bc.restrictIdeal_exceptionalIdeal Z hs hZU₀)
      have h2 := EtaleChart.ideal_eq_span_coord cV V.2 (Blowup.exceptionalIdeal π Z) {s} h1
      simpa using h2
    have hEpow : ∀ (t : ℕ) (C : X₁.IdealSheafData),
        (Blowup.exceptionalIdeal π Z ^ t * C).ideal V = Ideal.span {cV.coord s ^ t} * C.ideal V := by
      intro t C
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show (Blowup.exceptionalIdeal π Z).ideal V ^ t * C.ideal V
        = Ideal.span {cV.coord s ^ t} * C.ideal V
      rw [hE, Ideal.span_singleton_pow]
    let algU : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, (U₀ : X.Opens)) := c₀.algebra
    let algV : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X₁, (V : X₁.Opens)) := cV.algebra
    let kU : Algebra k Γ(X, (U₀ : X.Opens)) := sectionsAlgebra k p (U₀ : X.Opens)
    let kV : Algebra k Γ(X₁, (V : X₁.Opens)) := sectionsAlgebra k (π ≫ p) (V : X₁.Opens)
    have towerU := c₀.isScalarTower
    have towerV := cV.isScalarTower
    have feU := c₀.algebra_formallyEtale U₀.2
    have feV := cV.algebra_formallyEtale V.2
    let φA : Γ(X, (U₀ : X.Opens)) →ₐ[k] Γ(X₁, (V : X₁.Opens)) :=
      { (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom with
        commutes' := fun a => sectionsAlgebraMap_appLE_apply k p π _ _ hVU a }
    have hφ : ∀ y : Γ(X, (U₀ : X.Opens)), φA y
        = (X₁.presheaf.map (homOfLE hVdom).op).hom
            ((π.appLE (U₀ : X.Opens) Bc.domain Bc.domain_le).hom y) := by
      intro y
      show (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom y = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have hmap : ∀ J : Ideal Γ(X, (U₀ : X.Opens)),
        Ideal.map φA J
          = Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom J := fun J => rfl
    have hcoordU : ∀ i : ULift.{u} (Fin n),
        @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU i
          = c₀.coord i.down := by
      rintro ⟨i⟩
      exact c₀.etaleCoordinates_coord i
    have hcoordV : ∀ i : ULift.{u} (Fin n),
        @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV i
          = cV.coord i.down := by
      rintro ⟨i⟩
      exact cV.etaleCoordinates_coord i
    have hcoordVs :
        @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
          (ULift.up s) = cV.coord s := cV.etaleCoordinates_coord s
    have hin : ∀ i ∈ uliftFinset n S, i ≠ (ULift.up s : ULift.{u} (Fin n)) →
        φA (@EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU i)
          = @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV i *
            @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
              (ULift.up s) := by
      intro i hi his
      have hids : i.down ≠ s := fun hh => his (ULift.ext i (ULift.up s) hh)
      have hmem : i.down ∈ S := down_mem_of_mem_uliftFinset hi
      rw [hcoordU i, hcoordV i, hcoordVs]
      rw [hφ, Bc.appLE_coord_of_mem i.down hmem hids, map_mul, hcoordres, hcoordres]
    have hsc : φA (@EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU
          (ULift.up s))
        = @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
            (ULift.up s) := by
      rw [hcoordU (ULift.up s), hcoordVs]
      rw [hφ, Bc.appLE_coord_self, hcoordres]
    have hout : ∀ i ∉ uliftFinset n S,
        φA (@EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU i)
          = @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV i := by
      intro i hi
      have hid : i.down ∉ S := fun hh => hi ((mem_uliftFinset S i).mpr hh)
      rw [hcoordU i, hcoordV i]
      rw [hφ, Bc.appLE_coord_of_not_mem i.down hid, hcoordres]
    have hsT : (ULift.up s : ULift.{u} (Fin n)) ∈ uliftFinset n S := up_mem_uliftFinset hs
    have hnzd : @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
        (ULift.up s) ∈ nonZeroDivisors Γ(X₁, (V : X₁.Opens)) := by
      rw [hcoordVs]
      exact coord_mem_nonZeroDivisors V.2 cV s
    have hJ : Ideal.map φA (I.ideal U₀) ≤
        Ideal.span {(@EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
          (ULift.up s)) ^ m} * (controlledTransform π Z I m hπ hI).ideal V := by
      have h1 : Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom (I.ideal U₀)
          ≤ (I.comap π).ideal V :=
        I.map_appLE_le_comap_ideal π U₀ V hVU
      rw [← exceptionalIdeal_pow_mul_controlledTransform π Z I m hπ hI,
        hEpow m (controlledTransform π Z I m hπ hI)] at h1
      rw [hcoordVs, hmap]
      exact h1
    have hring := EtaleCoordinates.map_derivIdealIterate_le_span_pow_mul k (ULift.{u} (Fin n))
      Γ(X, (U₀ : X.Opens)) Γ(X₁, (V : X₁.Opens)) φA (uliftFinset n S) (ULift.up s)
      hin hsc hout hsT hnzd (I.ideal U₀) ((controlledTransform π Z I m hπ hI).ideal V) m hJ j hj
    rw [hcoordVs] at hring
    rw [(derivIdealSheafIterate k p j I).comap_ideal_eq_map_appLE π U₀ V hVU,
      derivIdealSheafIterate_ideal,
      hEpow (m - j) (derivIdealSheafIterate k (π ≫ p) j (controlledTransform π Z I m hπ hI)),
      derivIdealSheafIterate_ideal, ← hmap]
    exact hring
  · have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
      Blowup.blowupIsIsoOffCenter X X₁ π Z hπ
    have hx : x ∈ π ⁻¹ᵁ Z.support.compl := by exact hxs
    obtain ⟨V, hxV, hVW, heq⟩ :=
      exists_affineOpen_comap_derivIdealSheafIterate_eq k p π Z.support.compl x hx j I
    refine ⟨V, hxV, ?_⟩
    rw [heq]
    have h2 := derivIdealSheafIterate_pow_mul_le k (π ≫ p) (Blowup.exceptionalIdeal π Z)
      (controlledTransform π Z I m hπ hI) m j hj
    rw [exceptionalIdeal_pow_mul_controlledTransform π Z I m hπ hI] at h2
    exact Scheme.IdealSheafData.le_def.mp h2 V
end FunctorialResolution.EmbeddedResolution
