-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.maxContactIdealTunedSheafEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:59:56.572878+00:00
-- url     : https://prove2.me/submissions/d795c9a9-2d49-481e-8c7e-b0bb5ea6a2c1

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_a0.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactCoordinate
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_c0.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdeal
import Definitions.hex_42.hex_74.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdealSheaf
import Theorems.hex_37.hex_3b.Thm_FunctorialResolution_EmbeddedResolution_tunedSheaf_ideal
import Theorems.hex_d5.hex_65.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_tunedSheaf_succ
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_1e.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_add
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_89.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_one
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_6d.hex_55.Thm_FunctorialResolution_EmbeddedResolution_tunedIdeal_one_le_derivIdealIterate
import Theorems.hex_df.hex_79.Thm_FunctorialResolution_EmbeddedResolution_tuningMonomial_eq_prod
import Theorems.hex_43.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_tuningMonomial_le_tunedIdeal
import Theorems.hex_a6.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_tuningWeight_eq_sum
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.exceptionalIdeal_id
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


attribute [local simp] FunctorialResolution.EmbeddedResolution.tunedSheaf_ideal
section
universe u
open AlgebraicGeometry CategoryTheory
namespace FunctorialResolution.EmbeddedResolution
private theorem pow_derivIdealIterate_pred_le_tunedIdeal (k : Type u) [CommRing k] {S : Type u}
    [CommRing S] [Algebra k S] (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (derivIdealIterate k (m - 1) J) ^ t ≤ tunedIdeal k J m t := by
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have hmono : tuningMonomial k J m (fun j => if j = m - 1 then t else 0)
      = (derivIdealIterate k (m - 1) J) ^ t := by
    rw [tuningMonomial_eq_prod]
    refine (Finset.prod_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp
  have hw : tuningWeight m (fun j => if j = m - 1 then t else 0) = t := by
    rw [tuningWeight_eq_sum]
    refine (Finset.sum_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp [h1]
  rw [← hmono]
  exact tuningMonomial_le_tunedIdeal k J m t _ (le_of_eq hw.symm)
private theorem derivIdealSheafIterate_pow_le_tunedSheaf (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (derivIdealSheafIterate k p (m - 1) I) ^ t ≤ tunedSheaf k p I m t := by
  have h : ∀ U : X.affineOpens,
      ((derivIdealSheafIterate k p (m - 1) I) ^ t).ideal U ≤ (tunedSheaf k p I m t).ideal U := by
    intro U
    have hpow : ((derivIdealSheafIterate k p (m - 1) I) ^ t).ideal U
        = ((derivIdealSheafIterate k p (m - 1) I).ideal U) ^ t :=
      congrFun (show ((derivIdealSheafIterate k p (m - 1) I) ^ t).ideal
          = (derivIdealSheafIterate k p (m - 1) I).ideal ^ t by
        rw [Scheme.IdealSheafData.ideal_pow]) U
    rw [hpow, derivIdealSheafIterate_ideal, tunedSheaf_ideal]
    exact @pow_derivIdealIterate_pred_le_tunedIdeal k _ Γ(X, U.1) _ (sectionsAlgebra k p U.1)
      (I.ideal U) m hm t
  exact h
private theorem tunedSheaf_one_eq_derivIdealSheafIterate (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    tunedSheaf k p I m 1 = derivIdealSheafIterate k p (m - 1) I := by
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (tunedSheaf k p I m 1).ideal U ≤ (derivIdealSheafIterate k p (m - 1) I).ideal U := by
      intro U
      rw [tunedSheaf_ideal, derivIdealSheafIterate_ideal]
      exact @tunedIdeal_one_le_derivIdealIterate k _ Γ(X, U.1) _ (sectionsAlgebra k p U.1) (I.ideal U) m hm
    exact h
  · have h := derivIdealSheafIterate_pow_le_tunedSheaf k p I m hm 1
    rwa [pow_one] at h
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution : MaxContactIdealTunedSheafEq.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s hs
  have h3 : ∀ t : ℕ, derivIdealSheaf k p (tunedSheaf k p I m (t + 1)) = tunedSheaf k p I m t :=
    derivIdealSheaf_tunedSheaf_succ k X p I m hm hmax
  have step : ∀ j t : ℕ, j ≤ t →
      derivIdealSheafIterate k p j (tunedSheaf k p I m t) = tunedSheaf k p I m (t - j) := by
    intro j
    induction j with
    | zero =>
        intro t _
        rw [derivIdealSheafIterate_zero, Nat.sub_zero]
    | succ n ih =>
        intro t ht
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hn : n ≤ t' := by omega
        have he : t' + 1 - (n + 1) = t' - n := by omega
        rw [he, derivIdealSheafIterate_add k p n 1 (tunedSheaf k p I m (t' + 1)),
          derivIdealSheafIterate_one, h3 t', ih t' hn]
  have hstep := step (s - 1) s (by omega)
  have he2 : s - (s - 1) = 1 := by omega
  rw [hstep, he2, tunedSheaf_one_eq_derivIdealSheafIterate k p I m hm]
end FunctorialResolution.EmbeddedResolution
