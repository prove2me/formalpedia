-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.DivisorReduction.isStrictPullbackBlowupSeq_restrictTwistedToDivisor_of_get_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:06.971654+00:00
-- url     : https://prove2.me/submissions/2590d1ad-6223-4204-bcb1-e97c75477a1b

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ed.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothPullbackCompatibility
import Definitions.hex_0a.hex_63.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_SmoothBaseChangeOnDivisor
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_96.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_BoundaryReindexing
import Theorems.hex_db.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_map_comap_id
import Theorems.hex_e1.hex_2a.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_containedComponentsIdeal_withBoundary_congr
import Theorems.hex_c6.hex_f0.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isStrictPullbackBlowupSeq_restrictToBoundaryDivisor_of_get_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem eq_comap_id_of_eq {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]
  exact h
private theorem sameNontrivialBoundary_map_comap_id {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : MarkedIdealWithBoundary.SameNontrivialBoundary A B) :
    MarkedIdealWithBoundary.SameNontrivialBoundary A (B.map fun D => D.comap (𝟙 X)) := by
  rw [map_comap_id]
  exact h
namespace DivisorReduction
end DivisorReduction
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.DivisorReduction
namespace FunctorialResolution.EmbeddedResolution.DivisorReduction
theorem _root_.solution
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (n : ℕ) (L O : PrincipalizationAssignment.{u}) (hL : IsMaxOrderReduction (fun d => d < n) L O)
    (hbc : SmoothPullbackCompatibility.{u}) (hsh : BoundaryReindexingInvariance.{u})
    (T : MarkedIdealWithBoundary.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBE : MarkedIdealWithBoundary.SameNontrivialBoundary (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).IsAdmissible)
    (hdim₁ : (T.withBoundary L₁).krullDimSucc ≤ n)
    (hO₁ : (T.withBoundary L₁).IsOrderBoundedByMult)
    (hDB₁ : (T.withBoundary L₁).IsBalanced hV₁.locallyOfFiniteType)
    (hcs₁ : (orderAtLeastLocus (T.withBoundary L₁).ideal (T.withBoundary L₁).mult).Nonempty)
    (hV₂ : (T.withBoundary L₂).IsAdmissible)
    (hdim₂ : (T.withBoundary L₂).krullDimSucc ≤ n)
    (hO₂ : (T.withBoundary L₂).IsOrderBoundedByMult)
    (hDB₂ : (T.withBoundary L₂).IsBalanced hV₂.locallyOfFiniteType)
    (hcs₂ : (orderAtLeastLocus (T.withBoundary L₂).ideal (T.withBoundary L₂).mult).Nonempty)
    (hZ : containedComponentsIdeal (T.withBoundary L₁) j₁ hj₁ ≠ ⊤) :
    IsStrictPullbackBlowupSeq
      (divisorPullbackMap (T.withBoundary L₁) j₁ hj₁ (lowerIdealAfterBlowup (T.withBoundary L₁) j₁ hj₁)
        (lowerBoundaryAfterBlowup (T.withBoundary L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (restrictTwistedToDivisor (T.withBoundary L₂) j₂ hj₂)).toSequenceOfBlowups
      (L (restrictTwistedToDivisor (T.withBoundary L₁) j₁ hj₁)).toSequenceOfBlowups := by
  have hZ₂ : containedComponentsIdeal (T.withBoundary L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← containedComponentsIdeal_withBoundary_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact hZ
  have hI := eq_comap_id_of_eq (hsh.lowerIdealPre_shift T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := sameNontrivialBoundary_map_comap_id (hsh.boundaryEquiv_restrictedBoundary_reindex T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBE)
  have hVa : (restrictTwistedToDivisor (T.withBoundary L₁) j₁ hj₁).IsAdmissible :=
    hfacts.valid_lowerPre (T.withBoundary L₁) hV₁ hO₁ hDB₁ j₁ hj₁ hZ
  have hVb : (restrictTwistedToDivisor (T.withBoundary L₂) j₂ hj₂).IsAdmissible :=
    hfacts.valid_lowerPre (T.withBoundary L₂) hV₂ hO₂ hDB₂ j₂ hj₂ hZ₂
  have hda : (restrictTwistedToDivisor (T.withBoundary L₁) j₁ hj₁).krullDimSucc < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt (T.withBoundary L₁) hV₁ hcs₁ j₁ hj₁
      (lowerIdealAfterBlowup (T.withBoundary L₁) j₁ hj₁)
      (lowerBoundaryAfterBlowup (T.withBoundary L₁) j₁ hj₁)) hdim₁
  have hdb : (restrictTwistedToDivisor (T.withBoundary L₂) j₂ hj₂).krullDimSucc < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt (T.withBoundary L₂) hV₂ hcs₂ j₂ hj₂
      (lowerIdealAfterBlowup (T.withBoundary L₂) j₂ hj₂)
      (lowerBoundaryAfterBlowup (T.withBoundary L₂) j₂ hj₂)) hdim₂
  exact isStrictPullbackBlowupSeq_restrictToBoundaryDivisor_of_get_eq hbc hsh n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (lowerIdealAfterBlowup (T.withBoundary L₁) j₁ hj₁) (lowerBoundaryAfterBlowup (T.withBoundary L₁) j₁ hj₁)
    (lowerIdealAfterBlowup (T.withBoundary L₂) j₂ hj₂) (lowerBoundaryAfterBlowup (T.withBoundary L₂) j₂ hj₂)
    hI hE hVa hda hVb hdb
end FunctorialResolution.EmbeddedResolution.DivisorReduction
