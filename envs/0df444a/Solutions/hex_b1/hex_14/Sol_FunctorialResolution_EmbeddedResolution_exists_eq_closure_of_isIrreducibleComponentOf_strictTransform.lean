-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_eq_closure_of_isIrreducibleComponentOf_strictTransform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:36:39.824464+00:00
-- url     : https://prove2.me/submissions/5f88dd98-2c8e-4f70-b9fb-5fb484b23c96

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_0b.hex_87.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupIsoOffCenter
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_2c.hex_77.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_StrictTransformComponents
import Theorems.hex_a6.hex_fe.Thm_FunctorialResolution_EmbeddedResolution_exists_isOpen_inter_subset_of_maximal
import Theorems.hex_b3.hex_94.Thm_FunctorialResolution_EmbeddedResolution_exists_lift_of_specializes_of_isBlowupAlongIdealSheaf
import Theorems.hex_5c.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_notMem_support_exceptionalIdeal
import Theorems.hex_d4.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_isNoetherian
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_fd.hex_70.Thm_FunctorialResolution_EmbeddedResolution_support_strictTransform_eq_closure_preimage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.structMap) →
        HasStrictNormalCrossingsWith T.structMap Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), Blowup.IsBlowupAlongIdealSheaf π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              IsIrreducibleComponentOf C' (↑(Blowup.strictTransform π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (Blowup.exceptionalIdeal π Z).support ∧
                IsIrreducibleComponentOf C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z _hsm _hsnc X' π hπ D _hD C' hC'
  have hTnoeth : AlgebraicGeometry.IsNoetherian T.scheme := hT.isNoetherian
  have hX'noeth : AlgebraicGeometry.IsNoetherian X' := isNoetherian_of_isBlowupAlongIdealSheaf hπ
  have hX'loc : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have hX'top : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨hC'irr, hC'sub, hC'max⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have hSclosed : IsClosed (↑(Blowup.strictTransform π Z D).support : Set ↥X') :=
    (Blowup.strictTransform π Z D).support.2
  have hSeq : (↑(Blowup.strictTransform π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    support_strictTransform_eq_closure_preimage π Z D
  have hC'closed : IsClosed C' := by
    have h1 : closure C' = C' :=
      hC'max (closure C') hC'irr.closure subset_closure
        (hSclosed.closure_subset_iff.mpr hC'sub)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober hC'irr hC'closed
  have hη'' : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, hOopen, hOne, hOsub⟩ :=
    exists_isOpen_inter_subset_of_maximal (↑(Blowup.strictTransform π Z D).support : Set ↥X')
      hSclosed C' hC'irr hC'sub hC'max
  obtain ⟨w, hwO, hwS⟩ := hOne
  have hwA : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← hSeq]; exact hwS
  obtain ⟨a, haO, haA⟩ := mem_closure_iff.mp hwA O hOopen hwO
  have haA' : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := haA
  have haS : a ∈ (↑(Blowup.strictTransform π Z D).support : Set ↥X') := by
    rw [hSeq]
    exact subset_closure haA
  have haC' : a ∈ C' := hOsub ⟨haO, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have haV : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := haA'.2
  have hη'V : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [hη'']; exact haC'
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen haV
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have hπη' : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := hη'V
  have hη'S : η' ∈ (↑(Blowup.strictTransform π Z D).support : Set ↥X') := by
    refine hC'sub ?_
    rw [← hη'']
    exact subset_closure rfl
  have hπη'D : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← hSeq]; exact hη'S
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have hCirr : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have hCsub : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr hπη'D) D.support.2
  have hCmax : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ hC₂irr hCC₂ hC₂D
    obtain ⟨ξ, hgen2⟩ := QuasiSober.sober hC₂irr.closure isClosed_closure
    have hξ2 : closure ({ξ} : Set ↥T.scheme) = closure C₂ := hgen2
    have hξD : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← hξ2]; exact subset_closure rfl
      exact (closure_minimal hC₂D D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [hξ2]
      exact subset_closure (hCC₂ (subset_closure rfl))
    have hξZ : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact hπη' ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      exists_lift_of_specializes_of_isBlowupAlongIdealSheaf π Z hπ ξ hξZ η' hπη' hspec
    have hx1' : (⇑π.base) x = ξ := hx1
    have hxmem : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [hx1']
      exact ⟨hξD, hξZ⟩
    have hxS : x ∈ (↑(Blowup.strictTransform π Z D).support : Set ↥X') := by
      rw [hSeq]
      exact subset_closure hxmem
    have hclx : closure ({x} : Set ↥X') ⊆ (↑(Blowup.strictTransform π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) hSclosed
    have hsub2 : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← hη'']
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      hC'max (closure ({x} : Set ↥X')) isIrreducible_singleton.closure hsub2 hclx
    have hxC' : x ∈ closure ({η'} : Set ↥X') := by
      rw [hη'', ← heq]
      exact subset_closure rfl
    have himg : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, hxC', rfl⟩
    rw [Set.image_singleton] at himg
    have hξC : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← hx1']; exact himg
    refine Set.Subset.antisymm ?_ hCC₂
    refine subset_trans subset_closure ?_
    rw [← hξ2]
    exact closure_minimal (Set.singleton_subset_iff.mpr hξC) isClosed_closure
  have hcomp : IsIrreducibleComponentOf (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨hCirr, hCsub, hCmax⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), hη''.symm,
    notMem_support_exceptionalIdeal π Z η' hπη', hcomp, ?_, rfl⟩
  intro hsub
  exact hπη' (hsub (subset_closure rfl))
end FunctorialResolution.EmbeddedResolution
