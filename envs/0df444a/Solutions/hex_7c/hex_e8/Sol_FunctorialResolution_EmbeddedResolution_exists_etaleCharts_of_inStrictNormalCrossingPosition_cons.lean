-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_etaleCharts_of_inStrictNormalCrossingPosition_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:16:15.378183+00:00
-- url     : https://prove2.me/submissions/24b15058-8223-4faf-acd9-669a1bd5580a

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AdaptedParameters
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_37.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsAddHypersurface
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_f9.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_exists_etaleChart
import Theorems.hex_74.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_InStrictNormalCrossingPositionAt_exists_etaleChart
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_d1.hex_d7.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart
import Theorems.hex_e8.hex_24.Thm_FunctorialResolution_EmbeddedResolution_inStrictNormalCrossingPosition_iff
import Theorems.hex_fd.hex_de.Thm_FunctorialResolution_EmbeddedResolution_notMem_support_of_mem_opens_of_restrictIdeal_eq_top
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def



set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (N : List X.IdealSheafData)
    (hN : InStrictNormalCrossingPosition p (H :: N)) (hZ : HasStrictNormalCrossingsWith p Z N) (hHZ : H ≤ Z)
    (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (m : ℕ) (c : EtaleChart p U m)
      (lab : ℕ → Option (Fin m)) (S : Finset (Fin m)) (m' : ℕ) (c' : EtaleChart p U m')
      (j0 : Fin m') (lab' : ℕ → Option (Fin m')),
      restrictIdeal Z U = c.coordIdeal S ∧
      restrictIdeal H U = c'.coordIdeal {j0} ∧
      IsCoordLabeling c lab N ∧
      LabelingInjective lab N.length ∧
      IsCoordLabeling c' (fun i => lab' (i + 1)) N ∧
      (∀ i : ℕ, i < N.length → lab' (i + 1) ≠ some j0) := by
  obtain ⟨U₁, hxU₁, m₁, c₁, a₁, S₁, hinj₁, hnone₁, hsome₁, hZU₁⟩ := hZ.exists_etaleChart hx
  have hptN := ((inStrictNormalCrossingPosition_iff p (H :: N)).mp hN).2 x
  obtain ⟨U₂, hxU₂, m₂, c₂, a₂, hinj₂, hnone₂, hsome₂⟩ := hptN.exists_etaleChart
  obtain ⟨V, hVaff, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨hxU₁, hxU₂⟩
  have hVU₁ : V ≤ U₁ := le_trans hVW inf_le_left
  have hVU₂ : V ≤ U₂ := le_trans hVW inf_le_right
  have hlen0 : 0 < (H :: N).length := by simp
  have hHsupp : x ∈ H.support := Scheme.IdealSheafData.support_antitone hHZ hx
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m₂, a₂ 0 = some j0 := by
    cases hcase : a₂ 0 with
    | none =>
        exfalso
        have h := hnone₂ 0 hlen0 hcase
        simp only [List.getElem_cons_zero] at h
        exact notMem_support_of_mem_opens_of_restrictIdeal_eq_top H U₂ h x hxU₂ hHsupp
    | some j => exact ⟨j, rfl⟩
  refine ⟨V, hVaff, hxV, m₁, c₁.restrict hVU₁, a₁, S₁, m₂, c₂.restrict hVU₂, j0, a₂,
    restrictIdeal_eq_restrict_coordIdeal_of_le hVU₁ c₁ Z S₁ hZU₁, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hsome₂ 0 hlen0 j0 hj0
    simp only [List.getElem_cons_zero] at h
    exact restrictIdeal_eq_restrict_coordIdeal_of_le hVU₂ c₂ H {j0} h
  · intro i hi
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · exact restrictIdeal_eq_top_of_le (N[i]'hi) hVU₁ (hnone₁ i hi hn)
    · exact restrictIdeal_eq_restrict_coordIdeal_of_le hVU₁ c₁ (N[i]'hi) {j} (hsome₁ i hi j hs)
  · intro i i' hi hi' j h h'
    exact hinj₁ i hi i' hi' j h h'
  · intro i hi
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · have h := hnone₂ (i + 1) hi' hn
      simp only [List.getElem_cons_succ] at h
      exact restrictIdeal_eq_top_of_le (N[i]'hi) hVU₂ h
    · have h := hsome₂ (i + 1) hi' j hs
      simp only [List.getElem_cons_succ] at h
      exact restrictIdeal_eq_restrict_coordIdeal_of_le hVU₂ c₂ (N[i]'hi) {j} h
  · intro i hi hcon
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    have hzero := hinj₂ (i + 1) hi' 0 hlen0 j0 hcon hj0
    omega
end FunctorialResolution.EmbeddedResolution
