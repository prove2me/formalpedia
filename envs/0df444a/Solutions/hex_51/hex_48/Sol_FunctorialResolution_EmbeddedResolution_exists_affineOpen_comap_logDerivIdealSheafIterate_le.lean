-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_affineOpen_comap_logDerivIdealSheafIterate_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:22:04.76712+00:00
-- url     : https://prove2.me/submissions/27d7cdc8-30c5-4469-95fd-824eda6d46d2

import Mathlib
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_c0.hex_b9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_AffineSpaceCoordinateBlowup
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_1b.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_BlowupDerivativeIdealBound
import Definitions.hex_d2.hex_f7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativesInBlowupCharts
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_3a.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdealSheafOpenImmersion
import Definitions.hex_05.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdeal
import Definitions.hex_e5.hex_66.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdealSheaf
import Definitions.hex_46.hex_0c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafSmoothPullback
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_6a.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_BlowupLogDerivativeIdealBound
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
import Theorems.hex_31.hex_7b.Thm_AlgebraicGeometry_Scheme_exists_affineOpens_mem_le
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_81.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_exists_isAffineOpen_mem_le_domain
import Theorems.hex_11.hex_3c.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_exceptionalIdeal
import Theorems.hex_85.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_coordIdeal_self
import Theorems.hex_f5.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_eq_top
import Theorems.hex_8a.hex_c1.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_mem_of_ne
import Theorems.hex_d5.hex_03.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictToStrictTransform_domain
import Theorems.hex_25.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_algebra_formallyEtale
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_ba.hex_47.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_etaleCoordinates_coord
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_c4.hex_55.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_isScalarTower
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_32.hex_53.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_map_logDerivIdealIterate_le_span_pow_mul
import Theorems.hex_52.hex_fa.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_exists_etaleChart_of_cons
import Theorems.hex_a1.hex_cf.Thm_FunctorialResolution_EmbeddedResolution_comap_derivIdealSheafIterate_le_exceptionalIdeal_pow_mul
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
import Theorems.hex_9d.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_40.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_ideal_eq_of_restrictIdeal_eq
import Theorems.hex_05.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealIterate_top_eq_derivIdealIterate
import Theorems.hex_7e.hex_02.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_ideal
import Theorems.hex_10.hex_34.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_le_derivIdealSheafIterate
import Theorems.hex_ca.hex_f2.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_zero
import Theorems.hex_a8.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheaf_ideal
import Theorems.hex_c7.hex_67.Thm_FunctorialResolution_EmbeddedResolution_mem_of_restrictIdeal_eq_coordIdeal_of_le
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupChart.restrictToStrictTransform_domain
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.logDerivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.logDerivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.logDerivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace FunctorialResolution.EmbeddedResolution
private theorem ideal_mul_apply {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl
private theorem ideal_pow_apply {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V
private theorem ideal_top_eq_top {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp
private theorem restrictIdeal_top_eq_top {Y : Scheme.{u}} (V : Y.Opens) :
    restrictIdeal (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _
private theorem ideal_le_ideal_of_le {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V
private theorem ideal_map_congr {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (strictTransformι π Z H)]
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((logDerivIdealSheafIterate k p H a K).comap π).ideal V ≤
        (Blowup.exceptionalIdeal π Z ^ (c - a) *
            logDerivIdealSheafIterate k (π ≫ p) (Blowup.strictTransform π Z H) a
              (controlledTransform π Z K c hπ hK)).ideal V := by
  have hsm : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
  obtain ⟨U0, hxU0, m, c0, S, aH, aE, hZ0, hHnone, hHsome, -, -, -, -⟩ :=
    hsnc.exists_etaleChart_of_cons hx₁
  obtain ⟨⟨U, hUaff⟩, hxU, hUU0⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ U0 := by
    apply AlgebraicGeometry.Scheme.exists_affineOpens_mem_le
    exact hxU0
  let c1 : EtaleChart p U m := c0.restrict hUU0
  have hZ1 : restrictIdeal Z U = c1.coordIdeal S :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hUU0 c0 Z S hZ0
  have hx₁U : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, hx₁B0⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c1 S hπ hZ1 x₁ hx₁U
  let B0 : BlowupChart π c1 S s := blowupChartOfIsBlowup π c1 S hπ hZ1 s hsS
  have hx₁B0' : x₁ ∈ B0.domain := hx₁B0
  obtain ⟨Vsub, hVsubDomain, hV0aff, hx₁V0⟩ := B0.exists_isAffineOpen_mem_le_domain x₁ hx₁B0'
  let B : BlowupChart π c1 S s := B0.restrict Vsub hVsubDomain
  have hdom : B.domain = Vsub := BlowupChart.restrict_domain B0 Vsub hVsubDomain
  have hBaff : IsAffineOpen B.domain := by rw [hdom]; exact hV0aff
  have hx₁B : x₁ ∈ B.domain := by rw [hdom]; exact hx₁V0
  have hEW : restrictIdeal (Blowup.exceptionalIdeal π Z) B.domain = B.chart.coordIdeal {s} :=
    B.restrictIdeal_exceptionalIdeal Z hsS hZ1
  have hEideal : (Blowup.exceptionalIdeal π Z).ideal ⟨B.domain, hBaff⟩
      = Ideal.span {B.chart.coord s} := by
    have h := EtaleChart.ideal_eq_span_coord B.chart hBaff (Blowup.exceptionalIdeal π Z) {s} hEW
    simpa using h
  refine ⟨⟨B.domain, hBaff⟩, hx₁B, ?_⟩
  have hofEqTop : restrictIdeal (Blowup.strictTransform π Z H) B.domain = ⊤ →
      ((logDerivIdealSheafIterate k p H a K).comap π).ideal ⟨B.domain, hBaff⟩ ≤
        (Blowup.exceptionalIdeal π Z ^ (c - a) *
            logDerivIdealSheafIterate k (π ≫ p) (Blowup.strictTransform π Z H) a
              (controlledTransform π Z K c hπ hK)).ideal ⟨B.domain, hBaff⟩ := by
    intro hST
    have hST2 : restrictIdeal (Blowup.strictTransform π Z H) B.domain
        = restrictIdeal (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, restrictIdeal_top_eq_top]
    have hST' : (Blowup.strictTransform π Z H).ideal ⟨B.domain, hBaff⟩ = ⊤ :=
      (ideal_eq_of_restrictIdeal_eq _ _ ⟨B.domain, hBaff⟩ hST2).trans (ideal_top_eq_top _)
    have h1 : (logDerivIdealSheafIterate k p H a K).ideal ⟨U, hUaff⟩ ≤
        (derivIdealSheafIterate k p a K).ideal ⟨U, hUaff⟩ :=
      ideal_le_ideal_of_le (logDerivIdealSheafIterate_le_derivIdealSheafIterate k p H a K) _
    have h2 : ((logDerivIdealSheafIterate k p H a K).comap π).ideal ⟨B.domain, hBaff⟩ ≤
        ((derivIdealSheafIterate k p a K).comap π).ideal ⟨B.domain, hBaff⟩ := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (logDerivIdealSheafIterate k p H a K) π
          ⟨U, hUaff⟩ ⟨B.domain, hBaff⟩ B.domain_le,
        Scheme.IdealSheafData.comap_ideal_eq_map_appLE (derivIdealSheafIterate k p a K) π
          ⟨U, hUaff⟩ ⟨B.domain, hBaff⟩ B.domain_le]
      exact Ideal.map_mono h1
    have h3 := comap_derivIdealSheafIterate_le_exceptionalIdeal_pow_mul k p π Z (H :: E) hsnc hπ
      K c hK a ha
    refine le_trans h2 (le_trans (ideal_le_ideal_of_le h3 ⟨B.domain, hBaff⟩) (le_of_eq ?_))
    rw [ideal_mul_apply, ideal_mul_apply, logDerivIdealSheafIterate_ideal, derivIdealSheafIterate_ideal,
      hST', logDerivIdealIterate_top_eq_derivIdealIterate]
  cases haH : aH with
  | none =>
      have hHU : restrictIdeal H U = ⊤ := restrictIdeal_eq_top_of_le H hUU0 (hHnone haH)
      exact hofEqTop (B.restrictIdeal_strictTransform_of_eq_top Z H hHU)
  | some t =>
      have hHU : restrictIdeal H U = c1.coordIdeal {t} :=
        restrictIdeal_eq_restrict_coordIdeal_of_le hUU0 c0 H {t} (hHsome t haH)
      by_cases hts : t = s
      · subst hts
        exact hofEqTop (B.restrictIdeal_strictTransform_coordIdeal_self Z H hsS hZ1 hHU)
      · have htS : t ∈ S :=
          mem_of_restrictIdeal_eq_coordIdeal_of_le hUaff c1 Z H S t hHZ hHU hZ1 (π.base x₁) hxU hx₁
        have hSTW : restrictIdeal (Blowup.strictTransform π Z H) B.domain = B.chart.coordIdeal {t} :=
          B.restrictIdeal_strictTransform_of_mem_of_ne Z H hsS hZ1 t htS hts hHU
        have hHideal : H.ideal ⟨U, hUaff⟩ = Ideal.span {c1.coord t} := by
          have h := EtaleChart.ideal_eq_span_coord c1 hUaff H {t} hHU
          simpa using h
        have hSTideal : (Blowup.strictTransform π Z H).ideal ⟨B.domain, hBaff⟩
            = Ideal.span {B.chart.coord t} := by
          have h := EtaleChart.ideal_eq_span_coord B.chart hBaff (Blowup.strictTransform π Z H) {t} hSTW
          simpa using h
        let algU : Algebra k Γ(X, U) := sectionsAlgebra k p U
        let algB : Algebra k Γ(X₁, B.domain) := sectionsAlgebra k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.domain_le).hom (sectionsAlgebraMap k p U r)
              = sectionsAlgebraMap k (π ≫ p) B.domain r :=
          sectionsAlgebraMap_appLE_apply k p π U B.domain B.domain_le
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.domain_le).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.domain_le).hom x := fun _ => rfl
        have hmapRestrict : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.domain_le).hom I :=
          fun I => ideal_map_congr φ (π.appLE U B.domain B.domain_le).hom hφ I
        have hcoordU : ∀ i : ULift.{u} (Fin m),
            @EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.coord i.down :=
          fun i => EtaleChart.etaleCoordinates_coord c1 i.down
        have hcoordW : ∀ i : ULift.{u} (Fin m),
            @EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.chart.algebra i
              = B.chart.coord i.down :=
          fun i => EtaleChart.etaleCoordinates_coord B.chart i.down
        have hcoordUt : @EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.coord t := EtaleChart.etaleCoordinates_coord c1 t
        have hcoordWt : @EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chart.algebra (ULift.up t) = B.chart.coord t :=
          EtaleChart.etaleCoordinates_coord B.chart t
        have hcoordWs : @EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chart.algebra (ULift.up s) = B.chart.coord s :=
          EtaleChart.etaleCoordinates_coord B.chart s
        have hin : ∀ i ∈ uliftFinset m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.chart.algebra i) *
                (@EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.chart.algebra (ULift.up s)) := by
          intro i hi hne
          rw [hcoordU i, hcoordW i, hcoordW (ULift.up s), hφ]
          exact B.appLE_coord_of_mem i.down (down_mem_of_mem_uliftFinset hi)
            (fun h => hne (congrArg ULift.up h))
        have hself : φ (@EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.chart.algebra
              (ULift.up s) := by
          rw [hcoordU (ULift.up s), hcoordW (ULift.up s), hφ]
          exact B.appLE_coord_self
        have hout : ∀ i ∉ uliftFinset m S,
            φ (@EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.chart.algebra i := by
          intro i hi
          rw [hcoordU i, hcoordW i, hφ]
          exact B.appLE_coord_of_not_mem i.down (fun h => hi (up_mem_uliftFinset h))
        have hnzd : (@EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chart.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [hcoordWs]
          exact coord_mem_nonZeroDivisors hBaff B.chart s
        have hJ : Ideal.map φ (K.ideal ⟨U, hUaff⟩) ≤
            Ideal.span {(@EtaleCoordinates.coord k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.chart.algebra (ULift.up s)) ^ c} *
              (controlledTransform π Z K c hπ hK).ideal ⟨B.domain, hBaff⟩ := by
          rw [hcoordWs, hmapRestrict]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← hEideal, ← ideal_pow_apply, ← ideal_mul_apply,
            exceptionalIdeal_pow_mul_controlledTransform π Z K c hπ hK]
          exact (Scheme.IdealSheafData.comap_ideal_eq_map_appLE K π ⟨U, hUaff⟩
            ⟨B.domain, hBaff⟩ B.domain_le).symm
        have key := @EtaleCoordinates.map_logDerivIdealIterate_le_span_pow_mul k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (sectionsAlgebra k p U) c1.algebra c1.isScalarTower
          (c1.algebra_formallyEtale hUaff)
          Γ(X₁, B.domain) _ (sectionsAlgebra k (π ≫ p) B.domain) B.chart.algebra
          B.chart.isScalarTower (B.chart.algebra_formallyEtale hBaff)
          φ (uliftFinset m S) (ULift.up s) _
          hin hself hout (up_mem_uliftFinset hsS) hnzd (ULift.up t) (up_mem_uliftFinset htS)
          (fun h => hts (congrArg ULift.down h))
          (K.ideal ⟨U, hUaff⟩) ((controlledTransform π Z K c hπ hK).ideal ⟨B.domain, hBaff⟩)
          c hJ a ha
        rw [hcoordUt, hcoordWs, hcoordWt, hmapRestrict] at key
        rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (logDerivIdealSheafIterate k p H a K) π
            ⟨U, hUaff⟩ ⟨B.domain, hBaff⟩ B.domain_le,
          logDerivIdealSheafIterate_ideal, hHideal, ideal_mul_apply, ideal_pow_apply, hEideal,
          logDerivIdealSheafIterate_ideal, hSTideal, Ideal.span_singleton_pow]
        exact key
end FunctorialResolution.EmbeddedResolution
