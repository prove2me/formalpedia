-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.DivisorReduction.divisorFamily_isPullbackBlowupSequence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:09:48.334125+00:00
-- url     : https://prove2.me/submissions/459fc203-ec09-4cd8-aa95-70cb4850e711

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ed.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothPullbackCompatibility
import Definitions.hex_fe.hex_ca.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorFamilyCenters
import Definitions.hex_0a.hex_63.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothBaseChangeOnDivisor
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_28.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Prepend
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_b3.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_EmptyPulledBackCenter
import Theorems.hex_bd.hex_6d.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_toSequenceOfBlowups_congr
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_9d.hex_d5.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isBlowupAlongIdealSheaf_id_comap_containedComponentsIdeal
import Theorems.hex_92.hex_6b.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isNoetherian_scheme_of_isAdmissible
import Theorems.hex_4e.hex_6c.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isPullback_divisorPullbackMap
import Theorems.hex_0d.hex_46.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_orderAtLeastLocus_withBoundary_pullbackAlong
import Theorems.hex_7c.hex_23.Thm_FunctorialResolution_EmbeddedResolution_IsPullbackBlowupSequence_prepend_of_comap_eq_top
import Theorems.hex_ef.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_IsPullbackBlowupSequence_prepend_of_comap_ne_top
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_ee.hex_1e.Thm_FunctorialResolution_EmbeddedResolution_divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq
import Theorems.hex_93.hex_38.Thm_FunctorialResolution_EmbeddedResolution_divisorFamily_canonicalAlgorithmRules_length_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.DivisorReduction
namespace FunctorialResolution.EmbeddedResolution.DivisorReduction
theorem _root_.solution (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : SmoothPullbackCompatibility.{u}) (hsf : FlatOfSmooth.{u}) (n : ℕ) (L : PrincipalizationAssignment.{u})
    (j : ℕ) (hdel : IsPullbackSeqOfEmptyBlowupSeq hres L j)
    (hlow : RestrictedPrincipalizationSmoothPullback n L j)
    (hshape : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hj : j < T.boundary.length),
      T.krullDimSucc ≤ n → T.IsOrderBoundedByMult → T.IsBalanced hV.locallyOfFiniteType →
      (orderAtLeastLocus T.ideal T.mult).Nonempty → DivisorReductionSeqEqAmbient hres L j T hV hj)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hdim : T.krullDimSucc ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (hBE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible)
    (hdim' : ((T.pullbackAlong Y q h).withBoundary E').krullDimSucc ≤ n)
    (hO' : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
    (hDB' : ((T.pullbackAlong Y q h).withBoundary E').IsBalanced hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsPullbackBlowupSequence h
      (((canonicalAlgorithmRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups) := by
  classical
  have hmult : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult := rfl
  by_cases hcs : (orderAtLeastLocus T.ideal T.mult).Nonempty
  · by_cases hcs' : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty
    · have hZeq : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE
          = (containedComponentsIdeal T j hj).comap h :=
        hbc.preIdeal_comap T hV Y q h hq E' hBE j hj hjE htake hV'
      have _hNT : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_isAdmissible T hV
      have _hNY : AlgebraicGeometry.IsNoetherian Y :=
        isNoetherian_scheme_of_isAdmissible ((T.pullbackAlong Y q h).withBoundary E') hV'
      have _hfl : AlgebraicGeometry.Flat h := hsf.flat_of_smooth T.scheme Y h inferInstance
      rw [divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j T,
        divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j ((T.pullbackAlong Y q h).withBoundary E')]
      rcases hshape T hV hj hdim hO hbal hcs with ⟨hZ, hpr, hmk, heq⟩ | ⟨hZ, hb, hpr, hmk, heq⟩
      · rcases hshape ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcs' with
          ⟨hZ', hpr', hmk', heq'⟩ | ⟨hZ', hb', hpr', hmk', heq'⟩
        · rw [heq, heq', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
              (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
            ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictToDivisor T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE) (restrictToDivisor T j hj)
              (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
                (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (restrictToDivisor T j hj))
              (hlow.isPullbackSeq_lowerTop T hV hdim hO hbal hj hcs Y q h hq E' hBE htake hV'
                hdim' hO' hDB' hjE hcs' hZ hZ'))
        · refine absurd ?_ hZ'
          rw [hZeq, hZ]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases hshape ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcs' with
          ⟨hZ', hpr', hmk', heq'⟩ | ⟨hZ', hb', hpr', hmk', heq'⟩
        · have htop : (containedComponentsIdeal T j hj).comap h = ⊤ := hZeq.symm.trans hZ'
          rw [heq, heq', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
          refine IsPullbackBlowupSequence.prepend_of_comap_eq_top ?_ (containedComponentsIdeal T j hj) hb htop
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
            ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
              Y h (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictTwistedToDivisor T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE) (restrictTwistedToDivisor T j hj)
              (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
                (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (restrictTwistedToDivisor T j hj))
              (hlow.isPullbackSeq_lowerMixed T hV hdim hO hbal hj hcs Y q h hq E' hBE htake hV'
                hdim' hO' hDB' hjE hcs' hZ htop hZ'))
        · have hne : (containedComponentsIdeal T j hj).comap h ≠ ⊤ := fun hcc => hZ' (hZeq.trans hcc)
          have hbb : Blowup.IsBlowupAlongIdealSheaf (𝟙 Y) ((containedComponentsIdeal T j hj).comap h) :=
            isBlowupAlongIdealSheaf_id_comap_containedComponentsIdeal hres hfacts j T Y q h E' hV' hj hjE hZeq
          rw [heq, heq', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.prepend_toSequenceOfBlowups_congr hZeq hb' hbb]
          refine IsPullbackBlowupSequence.prepend_of_comap_ne_top ?_ (containedComponentsIdeal T j hj) hb hbb hne
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
            ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
              Y h (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictTwistedToDivisor T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE) (restrictTwistedToDivisor T j hj)
              (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
                (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
              (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (restrictTwistedToDivisor T j hj))
              (hlow.isPullbackSeq_lowerPre T hV hdim hO hbal hj hcs Y q h hq E' hBE htake hV'
                hdim' hO' hDB' hjE hcs' hZ hne hZeq))
    · have hempty : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((canonicalAlgorithmRules hres).divisorFamily L j
          ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups).length = 0 := by
        refine divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE ?_
        rw [hmult]
        exact hempty
      exact hdel.isPullbackSeq_of_coSupport_empty T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : orderAtLeastLocus T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have hempty' : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ := by
      rw [orderAtLeastLocus_withBoundary_pullbackAlong hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups).length = 0 :=
      divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j T hV hdim hO hbal hj hempty
    have hlen' : (((canonicalAlgorithmRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups).length = 0 := by
      refine divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE ?_
      rw [hmult]
      exact hempty'
    exact hdel.isPullbackSeq_of_length_eq_zero T.scheme Y h _ _ hlen' hlen
end FunctorialResolution.EmbeddedResolution.DivisorReduction
