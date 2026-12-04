-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.DivisorReduction.divisorReductionSeq_eq_ambientBlowupSeq_or_prepend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:54:01.128412+00:00
-- url     : https://prove2.me/submissions/12dd8db9-24cd-4920-9a8f-31e0568128d9

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_38.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_AmbientEmbedding
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_fe.hex_ca.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorFamilyCenters
import Theorems.hex_03.hex_92.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_divisorReductionSeq_eq_of_containedComponentsIdeal_eq_top
import Theorems.hex_15.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_divisorReductionSeq_eq_of_isBlowupAlongIdealSheaf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
namespace DivisorReduction
theorem _root_.solution (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (L : PrincipalizationAssignment.{u}) (j : ℕ) (T : MarkedIdealWithBoundary.{u})
    [IsNoetherian T.scheme]
    (hV : T.IsAdmissible) (hj : j < T.boundary.length) (hO : T.IsOrderBoundedByMult)
    (hD : T.IsBalanced hV.locallyOfFiniteType)
    (hcs : orderAtLeastLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (DivisorReduction.containedComponentsIdeal T j hj = ⊤ ∧
        ∃ hpr : (MarkedBlowupSequenceData.ofMarkedSequence
            (L (DivisorReduction.restrictToDivisor T j hj))).toBlowupSequenceData.CentersContainNoComponent,
          ∃ _hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T)
                (L (DivisorReduction.restrictToDivisor T j hj)) hpr).IsMarked
              T.structMap T.ideal T.mult T.boundary,
            ∀ hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T)
                (L (DivisorReduction.restrictToDivisor T j hj)) hpr).IsMarked
              T.structMap T.ideal T.mult T.boundary,
              DivisorReduction.divisorReductionSeq hres blowupPreservesNoetherian T (fun S _ => L S) j =
                ((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                    (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T)
                    (L (DivisorReduction.restrictToDivisor T j hj)) hpr).toMarkedBlowupSequenceData
                  T.structMap T.ideal T.mult T.boundary hmk).toMarkedSequenceOfBlowups) ∨
      (DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤ ∧
        ∃ hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj),
          ∃ hpr : (MarkedBlowupSequenceData.ofMarkedSequence
              (L (DivisorReduction.restrictTwistedToDivisor T j hj))).toBlowupSequenceData.CentersContainNoComponent,
            ∃ _hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
                (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                  (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)
                  (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hpr)).IsMarked
                T.structMap T.ideal T.mult T.boundary,
              ∀ hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
                (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                  (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)
                  (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hpr)).IsMarked
                T.structMap T.ideal T.mult T.boundary,
                DivisorReduction.divisorReductionSeq hres blowupPreservesNoetherian T (fun S _ => L S) j =
                  ((BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
                      (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                        (DivisorReduction.lowerIdealAfterBlowup T j hj)
                        (DivisorReduction.lowerBoundaryAfterBlowup T j hj)
                        (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hpr)).toMarkedBlowupSequenceData
                    T.structMap T.ideal T.mult T.boundary hmk).toMarkedSequenceOfBlowups) := by
  have hcsne : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases hZ : DivisorReduction.containedComponentsIdeal T j hj = ⊤
  · have hvalid := hfacts.valid_lowerTop T hV hO hD j hj hZ
    have hpr : (MarkedBlowupSequenceData.ofMarkedSequence
        (L (DivisorReduction.restrictToDivisor T j hj))).toBlowupSequenceData.CentersContainNoComponent :=
      hfacts.properCenters (DivisorReduction.restrictToDivisor T j hj) hvalid hvalid.one_le_mult
        (L (DivisorReduction.restrictToDivisor T j hj))
    refine Or.inl ⟨hZ, hpr,
      hfacts.isMarked_pushedTop T hV hO hD j hj hZ hvalid
        (L (DivisorReduction.restrictToDivisor T j hj)) hpr, ?_⟩
    intro hmk
    exact DivisorReduction.divisorReductionSeq_eq_of_containedComponentsIdeal_eq_top hres
      blowupPreservesNoetherian T (fun S _ => L S) j hj hcs hZ
      ⟨hfacts.lowerTriple_dim_lt T hV hcsne j hj (DivisorReduction.lowerIdealWithoutBlowup T)
        (DivisorReduction.lowerBoundaryWithoutBlowup T), inferInstance⟩ hpr hmk
  · have hb := hfacts.isBlowup_id_preIdeal T hV j hj
    have hvalid := hfacts.valid_lowerPre T hV hO hD j hj hZ
    have hpr : (MarkedBlowupSequenceData.ofMarkedSequence
        (L (DivisorReduction.restrictTwistedToDivisor T j hj))).toBlowupSequenceData.CentersContainNoComponent :=
      hfacts.properCenters (DivisorReduction.restrictTwistedToDivisor T j hj) hvalid hvalid.one_le_mult
        (L (DivisorReduction.restrictTwistedToDivisor T j hj))
    refine Or.inr ⟨hZ, hb, hpr,
      hfacts.isMarked_pushedPre T hV hO hD j hj hZ hb hvalid
        (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hpr, ?_⟩
    intro hmk
    exact DivisorReduction.divisorReductionSeq_eq_of_isBlowupAlongIdealSheaf hres
      blowupPreservesNoetherian T (fun S _ => L S) j hj hcs hZ hb
      ⟨hfacts.lowerTriple_dim_lt T hV hcsne j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
        (DivisorReduction.lowerBoundaryAfterBlowup T j hj), inferInstance⟩ hpr hmk
end DivisorReduction
end FunctorialResolution.EmbeddedResolution
