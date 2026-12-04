-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.IsStrictPullbackBlowupSeq.prepend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:54:11.315705+00:00
-- url     : https://prove2.me/submissions/1011c054-1c5d-4f58-a991-78690114d295

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_37.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequenceOfBlowupsPullback
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_28.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Prepend
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_ae.hex_62.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_succ
import Theorems.hex_b9.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_zero
import Theorems.hex_2b.hex_c6.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_succ
import Theorems.hex_9f.hex_aa.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_zero
import Theorems.hex_14.hex_6e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_isoObjZero
import Theorems.hex_8b.hex_37.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_length
import Theorems.hex_88.hex_9f.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_succ
import Theorems.hex_33.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_4f.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChangeTowerObjZeroIso_hom
import Theorems.hex_90.hex_85.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_blowupMorphism
import Theorems.hex_1a.hex_30.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_center
import Theorems.hex_85.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_isoObjZero_hom
import Theorems.hex_7d.hex_44.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_length
import Theorems.hex_16.hex_54.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_schemeAt
import Theorems.hex_7c.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_center
import Theorems.hex_a0.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_length
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_isoObjZero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_maxOrderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_orderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChangeTowerObjZeroIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_isoObjZero_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_length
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


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace SequenceOfBlowupsPullback
variable {X X' : Scheme.{u}}
end SequenceOfBlowupsPullback
private theorem strictPrependComparisonMap_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hZ : Blowup.IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (hZ' : Blowup.IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSequenceOfBlowups.length → (d'.toSequenceOfBlowups.schemeAt i ⟶ d.toSequenceOfBlowups.schemeAt i))
    (h : 0 ≤ (BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups.length) :
    prependMapOfLevelwise φ Z hZ hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp
private theorem strictPrependComparisonMap_succ {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hZ : Blowup.IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (hZ' : Blowup.IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSequenceOfBlowups.length → (d'.toSequenceOfBlowups.schemeAt i ⟶ d.toSequenceOfBlowups.schemeAt i)) (n : ℕ)
    (h : n + 1 ≤ (BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups.length)
    (hn : n ≤ d'.toSequenceOfBlowups.length) :
    prependMapOfLevelwise φ Z hZ hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.toSequenceOfBlowups.schemeAt n) ≫ σ n hn ≫ 𝟙 (d.toSequenceOfBlowups.schemeAt n) = σ n hn
  simp
private theorem prepend_isoObjZero_hom {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : Blowup.IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prepend Z hZ d).toSequenceOfBlowups.isoZero.hom = 𝟙 Y := by
  rw [BlowupSequenceData.toSequenceOfBlowups_isoObjZero, BlowupSequenceData.prepend_isoObjZero, Iso.refl_hom]
private theorem eqToHom_conj_comp_eq_comp_of_heq_id {A B P Q : Scheme.{u}} (eP : P = A) (eQ : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (hJ : HEq J (𝟙 A)) :
    (eqToHom eP ≫ ψ ≫ eqToHom eQ.symm) ≫ I = J ≫ ψ := by
  subst eP
  subst eQ
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq hJ
  rw [h1, h2]
  simp
private theorem prepend_blowupMorphism_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : Blowup.IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prepend Z hZ d).toSequenceOfBlowups.transitionMapSucc 0 = d.toSequenceOfBlowups.isoZero.hom := by
  rw [BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.prepend_blowupMorphism_zero, BlowupSequenceData.toSequenceOfBlowups_isoObjZero]
private theorem prepend_center_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZ : Blowup.IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prepend Z hZ d).toSequenceOfBlowups.center 0 = Z :=
  (BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prepend Z hZ d) 0).trans
    (BlowupSequenceData.prepend_center_zero Z hZ d)
private theorem isPullback_congr {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
namespace IsStrictPullbackBlowupSeq
theorem _root_.solution {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (h : IsStrictPullbackBlowupSeq φ d'.toSequenceOfBlowups d.toSequenceOfBlowups) (Z : X.IdealSheafData)
    (hZ : Blowup.IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : Blowup.IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) :
    IsStrictPullbackBlowupSeq φ (BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups
      (BlowupSequenceData.prepend Z hZ d).toSequenceOfBlowups := by
  obtain ⟨hlen, σ, h0, hpb, hcen⟩ := h
  refine ⟨?_, prependMapOfLevelwise φ Z hZ hZ' σ, ?_, ?_, ?_⟩
  · rw [SequenceOfBlowupsPullback.prepend_length (Z.comap φ) hZ' d',
      SequenceOfBlowupsPullback.prepend_length Z hZ d, hlen]
  · exact eqToHom_conj_comp_eq_comp_of_heq_id
      (SequenceOfBlowupsPullback.prepend_schemeAt_zero (Z.comap φ) hZ' d')
      (SequenceOfBlowupsPullback.prepend_schemeAt_zero Z hZ d) φ
      ((BlowupSequenceData.prepend Z hZ d).toSequenceOfBlowups.isoZero.hom)
      ((BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups.isoZero.hom)
      (heq_of_eq (prepend_isoObjZero_hom Z hZ d))
      (heq_of_eq (prepend_isoObjZero_hom (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.toSequenceOfBlowups.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.toSequenceOfBlowups.isoZero.hom d.toSequenceOfBlowups.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact isPullback_congr (strictPrependComparisonMap_succ φ Z hZ hZ' σ 0 hi hz)
          (prepend_blowupMorphism_zero (Z.comap φ) hZ' d') (prepend_blowupMorphism_zero Z hZ d)
          (strictPrependComparisonMap_zero φ Z hZ hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups.length
            = d'.toSequenceOfBlowups.length + 1 := SequenceOfBlowupsPullback.prepend_length (Z.comap φ) hZ' d'
        have hn : n < d'.toSequenceOfBlowups.length := by omega
        exact isPullback_congr (strictPrependComparisonMap_succ φ Z hZ hZ' σ (n + 1) hi hn)
          (SequenceOfBlowupsPullback.prepend_blowupMorphism_succ (Z.comap φ) hZ' d' n)
          (SequenceOfBlowupsPullback.prepend_blowupMorphism_succ Z hZ d n)
          (strictPrependComparisonMap_succ φ Z hZ hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact SequenceOfBlowupsPullback.comap_eq_comap_eqToHom_comp_comp_eqToHom_of_heq
          (SequenceOfBlowupsPullback.prepend_schemeAt_zero (Z.comap φ) hZ' d')
          (SequenceOfBlowupsPullback.prepend_schemeAt_zero Z hZ d).symm φ Z (Z.comap φ) rfl
          ((BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups.center 0)
          ((BlowupSequenceData.prepend Z hZ d).toSequenceOfBlowups.center 0)
          (heq_of_eq (prepend_center_zero Z hZ d))
          (heq_of_eq (prepend_center_zero (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups.length
            = d'.toSequenceOfBlowups.length + 1 := SequenceOfBlowupsPullback.prepend_length (Z.comap φ) hZ' d'
        have hn : n < d'.toSequenceOfBlowups.length := by omega
        exact SequenceOfBlowupsPullback.comap_eq_comap_eqToHom_comp_comp_eqToHom_of_heq
          (SequenceOfBlowupsPullback.prepend_schemeAt_succ (Z.comap φ) hZ' d' n)
          (SequenceOfBlowupsPullback.prepend_schemeAt_succ Z hZ d n).symm (σ n hn.le)
          (d.toSequenceOfBlowups.center n) (d'.toSequenceOfBlowups.center n) (hcen n hn)
          ((BlowupSequenceData.prepend (Z.comap φ) hZ' d').toSequenceOfBlowups.center (n + 1))
          ((BlowupSequenceData.prepend Z hZ d).toSequenceOfBlowups.center (n + 1))
          (heq_of_eq (SequenceOfBlowupsPullback.prepend_center_succ Z hZ d n))
          (heq_of_eq (SequenceOfBlowupsPullback.prepend_center_succ (Z.comap φ) hZ' d' n))
end IsStrictPullbackBlowupSeq
end FunctorialResolution.EmbeddedResolution
