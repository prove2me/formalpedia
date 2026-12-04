-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_affineOpen_derivIdealSheafIterate_le_biSup_logDerivIdealSheafIterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:21:11.69582+00:00
-- url     : https://prove2.me/submissions/3636d635-43db-4e96-ad1f-3802fe154cca

import Mathlib
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_1b.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_BlowupDerivativeIdealBound
import Definitions.hex_14.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_ControlledTransformLogDerivativesInCharts
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_05.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdeal
import Definitions.hex_e5.hex_66.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdealSheaf
import Definitions.hex_46.hex_0c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafSmoothPullback
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_23.hex_0a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_StrictTransformLogDerivativeIdealSheaf
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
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
import Theorems.hex_c8.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_derivIdealIterate_le_iSup_logDerivIdealIterate_controlledTransform
import Theorems.hex_52.hex_fa.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_exists_etaleChart_of_cons
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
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
import Theorems.hex_08.hex_88.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_le
import Theorems.hex_9d.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_40.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_ideal_eq_of_restrictIdeal_eq
import Theorems.hex_05.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealIterate_top_eq_derivIdealIterate
import Theorems.hex_7e.hex_02.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_ideal
import Theorems.hex_ca.hex_f2.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_zero
import Theorems.hex_a8.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheaf_ideal
import Theorems.hex_c7.hex_67.Thm_FunctorialResolution_EmbeddedResolution_mem_of_restrictIdeal_eq_coordIdeal_of_le
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
import Theorems.hex_3e.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_sectionsAlgebraMap_appLE_apply
import Theorems.hex_03.hex_86.Thm_FunctorialResolution_EmbeddedResolution_smooth_comp_of_isBlowupAlongIdealSheaf
import Theorems.hex_1e.hex_54.Thm_FunctorialResolution_EmbeddedResolution_unitMultiIndex_apply
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.unitMultiIndex_apply


section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace FunctorialResolution.EmbeddedResolution
private theorem top_ideal_eq_top {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]
private theorem pow_ideal_eq_ideal_pow {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U
private theorem restrictIdeal_top {Y : Scheme.{u}} (U : Y.Opens) :
    restrictIdeal (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [restrictIdeal_eq_comap_ι]
private theorem ideal_affineOpen_eq_top_of_restrictIdeal_eq_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : restrictIdeal D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : restrictIdeal D V = restrictIdeal (⊤ : Y.IdealSheafData) V := by
    rw [restrictIdeal_top]
    exact h
  rw [ideal_eq_of_restrictIdeal_eq D ⊤ ⟨V, hV⟩ h2, top_ideal_eq_top]
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    [QuasiCompact (strictTransformι π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      Blowup.exceptionalIdeal π Z ^ (m - l) * L l = (derivIdealSheafIterate k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (derivIdealSheafIterate k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            logDerivIdealSheafIterate k (π ≫ p) (Blowup.strictTransform π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (derivIdealSheafIterate k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            logDerivIdealSheafIterate k (π ≫ p) (Blowup.strictTransform π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, hHtop, hHcoord, -, -, -, -⟩ :=
    hsnc.exists_etaleChart_of_cons hx₁
  obtain ⟨U', _mm2, hxU', hU'U, hU'aff, -⟩ := exists_etaleChart_le p (π.base x₁) U hxU
  obtain ⟨cU, hZU', hHU'⟩ : ∃ cU : EtaleChart p U' mm, restrictIdeal Z U' = cU.coordIdeal S ∧
      (restrictIdeal H U' = ⊤ ∨ ∃ t : Fin mm, restrictIdeal H U' = cU.coordIdeal {t}) := by
    refine ⟨c.restrict hU'U, restrictIdeal_eq_restrict_coordIdeal_of_le hU'U c Z S hZU, ?_⟩
    cases haH : aH with
    | none => exact Or.inl (FunctorialResolution.EmbeddedResolution.restrictIdeal_eq_top_of_le H hU'U (hHtop haH))
    | some t =>
        exact Or.inr ⟨t, restrictIdeal_eq_restrict_coordIdeal_of_le hU'U c H {t} (hHcoord t haH)⟩
  have hx₁U' : x₁ ∈ π ⁻¹ᵁ U' := hxU'
  obtain ⟨s, hs, hx₁dom⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π cU S hπ hZU' x₁ hx₁U'
  obtain ⟨B, hBaff, hx₁B⟩ : ∃ B : BlowupChart π cU S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, hVle, hVaff, hxV⟩ :=
      (blowupChartOfIsBlowup π cU S hπ hZU' s hs).exists_isAffineOpen_mem_le_domain x₁ hx₁dom
    refine ⟨(blowupChartOfIsBlowup π cU S hπ hZU' s hs).restrict V hVle, ?_, ?_⟩
    · rw [BlowupChart.restrict_domain]
      exact hVaff
    · rw [BlowupChart.restrict_domain]
      exact hxV
  have hcase : (Blowup.strictTransform π Z H).ideal ⟨B.domain, hBaff⟩ = ⊤ ∨
      ∃ t : Fin mm, (Blowup.strictTransform π Z H).ideal ⟨B.domain, hBaff⟩
          = Ideal.span {B.chart.coord t} ∧ t ≠ s ∧ t ∈ S := by
    rcases hHU' with hHtopU | ⟨t, hHt⟩
    · exact Or.inl (ideal_affineOpen_eq_top_of_restrictIdeal_eq_top _ hBaff
        (B.restrictIdeal_strictTransform_of_eq_top Z H hHtopU))
    · by_cases hts : t = s
      · subst hts
        exact Or.inl (ideal_affineOpen_eq_top_of_restrictIdeal_eq_top _ hBaff
          (B.restrictIdeal_strictTransform_coordIdeal_self Z H hs hZU' hHt))
      · have htS : t ∈ S :=
          mem_of_restrictIdeal_eq_coordIdeal_of_le hU'aff cU Z H S t hHZ hHt hZU'
            (π.base x₁) hxU' hx₁
        refine Or.inr ⟨t, ?_, hts, htS⟩
        rw [B.chart.ideal_eq_span_coord hBaff _ {t}
          (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZU' t htS hts hHt)]
        simp
  rcases hcase with hP | ⟨t, hP, hts, htS⟩
  · refine ⟨⟨B.domain, hBaff⟩, hx₁B, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      logDerivIdealSheafIterate k (π ≫ p) (Blowup.strictTransform π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [derivIdealSheafIterate_ideal, logDerivIdealSheafIterate_ideal, hP,
      logDerivIdealIterate_top_eq_derivIdealIterate, Nat.sub_zero]
  · refine ⟨⟨B.domain, hBaff⟩, hx₁B, ?_⟩
    let instS : Algebra k Γ(X, U') := sectionsAlgebra k p U'
    let instS₁ : Algebra k Γ(X₁, B.domain) := sectionsAlgebra k (π ≫ p) B.domain
    let instPS : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := cU.algebra
    let instPS₁ : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chart.algebra
    have instST : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      cU.isScalarTower
    have instST₁ : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chart.isScalarTower
    have instFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      cU.algebra_formallyEtale hU'aff
    have instFE₁ :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chart.algebra_formallyEtale hBaff
    let instDecEq : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have hcoordU : ∀ j : Fin mm,
        EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = cU.coord j :=
      fun j => cU.etaleCoordinates_coord j
    have hcoordV : ∀ j : Fin mm,
        EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.chart.coord j :=
      fun j => B.chart.etaleCoordinates_coord j
    have hBle : B.domain ≤ π ⁻¹ᵁ U' := B.domain_le
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain hBle).hom) with
        commutes' := fun x => sectionsAlgebraMap_appLE_apply k p π U' B.domain hBle x }
    obtain ⟨T, hmemT⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have hsT : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (hmemT ⟨s⟩).2 hs
    have hhT : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (hmemT ⟨t⟩).2 htS
    have hhs : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => hts (congrArg ULift.down hh)
    have hin : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ hiT hine
      rw [hcoordU, hcoordV, hcoordV]
      exact B.appLE_coord_of_mem i ((hmemT ⟨i⟩).1 hiT) (fun hh => hine (congrArg ULift.up hh))
    have hsc : φ (EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [hcoordU, hcoordV]
      exact B.appLE_coord_self
    have hout : ∀ i ∉ T,
        φ (EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ hiT
      rw [hcoordU, hcoordV]
      exact B.appLE_coord_of_not_mem i (fun hh => hiT ((hmemT ⟨i⟩).2 hh))
    have hnzd : EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [hcoordV]
      exact coord_mem_nonZeroDivisors hBaff B.chart s
    have hE : (Blowup.exceptionalIdeal π Z).ideal ⟨B.domain, hBaff⟩
        = Ideal.span {B.chart.coord s} := by
      rw [B.chart.ideal_eq_span_coord hBaff _ {s} (B.restrictIdeal_exceptionalIdeal Z hs hZU')]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, hBaff⟩ =
          Ideal.map φ (derivIdealIterate k i (A.ideal ⟨U', hU'aff⟩)) := by
      intro i hi
      have hmul : (Blowup.exceptionalIdeal π Z ^ (m - i) * L i).ideal ⟨B.domain, hBaff⟩ =
          (Blowup.exceptionalIdeal π Z ^ (m - i)).ideal ⟨B.domain, hBaff⟩ *
            (L i).ideal ⟨B.domain, hBaff⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [hcoordV, ← Ideal.span_singleton_pow, ← hE, ← pow_ideal_eq_ideal_pow, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ π ⟨U', hU'aff⟩ ⟨B.domain, hBaff⟩ hBle,
        derivIdealSheafIterate_ideal]
      rfl
    have key : derivIdealIterate k n ((L 0).ideal ⟨B.domain, hBaff⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, logDerivIdealIterate k
          (Ideal.span {EtaleCoordinates.coord k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, hBaff⟩) :=
      EtaleCoordinates.derivIdealIterate_le_iSup_logDerivIdealIterate_controlledTransform
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        hsT hin hsc hout hnzd hhT hhs (A.ideal ⟨U', hU'aff⟩)
        (fun i => (L i).ideal ⟨B.domain, hBaff⟩) m hL' n hn
    rw [hcoordV] at key
    rw [derivIdealSheafIterate_ideal]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have hre : logDerivIdealIterate k (Ideal.span {B.chart.coord t}) (n - i)
          ((L i).ideal ⟨B.domain, hBaff⟩) =
        (logDerivIdealSheafIterate k (π ≫ p) (Blowup.strictTransform π Z H) (n - i) (L i)).ideal
          ⟨B.domain, hBaff⟩ := by
      rw [logDerivIdealSheafIterate_ideal, hP]
    rw [hre]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      logDerivIdealSheafIterate k (π ≫ p) (Blowup.strictTransform π Z H) (n - l) (L l)) i hi) _
end FunctorialResolution.EmbeddedResolution
