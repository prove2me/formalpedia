-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.isomorphic_of_isStrictPullback_same_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:28:58.092265+00:00
-- url     : https://prove2.me/submissions/a1ac28c5-ae00-4e4d-92ce-70e985acad8c

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_48.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupSeqComparison
import Theorems.hex_f6.hex_bd.Thm_FunctorialResolution_EmbeddedResolution_blowupSeqLevelIsoZero_iso_hom_comp_isoObjZero
import Theorems.hex_e3.hex_31.Thm_FunctorialResolution_EmbeddedResolution_BlowupSeqLevelIso_hom_comp_blowupMorphism_eq_comp_iso_hom
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_a0.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_trans
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism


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
variable {V P : Scheme.{u}}
variable {f g : V ⟶ P} {C : SequenceOfBlowups V} {B₁ B₂ : SequenceOfBlowups P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.schemeAt i ⟶ B₁.schemeAt i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.schemeAt i ⟶ B₂.schemeAt i)}
  {a : ∀ i : ℕ, (C.schemeAt i).IdealSheafData}
namespace FunctorialResolution.EmbeddedResolution
namespace SequenceOfBlowups
theorem _root_.solution (B B' : SequenceOfBlowups P)
    {φ ψ : V ⟶ P} {D : SequenceOfBlowups V}
    (hlift : BlowupLiftEqOnControlledTransform.{u})
    (h₁ : IsStrictPullbackBlowupSeq φ D B) (h₂ : IsStrictPullbackBlowupSeq ψ D B')
    (hcov₁ : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.projectionToBase i).base x ∈ Set.range φ.base)
    (hcov₂ : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.projectionToBase i).base x ∈ Set.range ψ.base)
    (hdet₁ : ∀ i : ℕ, i < B.length → ∀ J : (B.schemeAt i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (hdet₂ : ∀ i : ℕ, i < B'.length → ∀ J : (B'.schemeAt i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.schemeAt i).IdealSheafData)
    (hzero : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      Blowup.exceptionalIdeal (D.transitionMapSucc i) (D.center i) * b (i + 1) = (b i).comap (D.transitionMapSucc i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.Isomorphic B' := by
  unfold IsStrictPullbackBlowupSeq at h₁ h₂
  obtain ⟨hlen1, s₁, hz1, hpb1, hc1⟩ := h₁
  obtain ⟨hlen2, s₂, hz2, hpb2, hc2⟩ := h₂
  have hd : BlowupSeqComparison φ ψ D B B' D.length s₁ s₂ b :=
    { zero_ideal := hzero
      isBlowup_B₁ := fun i hi => B.isBlowupAlongIdealSheaf_blowupMorphism i (by rw [← hlen1]; exact hi)
      isBlowup_B₂ := fun i hi => B'.isBlowupAlongIdealSheaf_blowupMorphism i (by rw [← hlen2]; exact hi)
      isBlowup_C := fun i hi => D.isBlowupAlongIdealSheaf_blowupMorphism i hi
      ideal_succ := hsucc
      ideal_le_center := hle
      center_C₁ := fun i hi => hc1 i hi
      center_C₂ := fun i hi => hc2 i hi
      cover₁ := fun i hi => hcov₁ i (by rw [← hlen1]; exact hi)
      cover₂ := fun i hi => hcov₂ i (by rw [← hlen2]; exact hi)
      lifting := hlift
      determined₁ := fun i hi => hdet₁ i (by rw [← hlen1]; exact hi)
      determined₂ := fun i hi => hdet₂ i (by rw [← hlen2]; exact hi)
      pullback₁ := hpb1
      pullback₂ := hpb2
      zero₁ := hz1
      zero₂ := hz2 }
  unfold SequenceOfBlowups.Isomorphic
  refine ⟨hlen1.symm.trans hlen2,
    fun i hi => (blowupSeqLevelIsoOfLE hd i (le_of_le_of_eq hi hlen1.symm)).iso, ?_, ?_, ?_⟩
  · exact blowupSeqLevelIsoZero_iso_hom_comp_isoObjZero hd
  · intro i hi
    have hiD : i < D.length := by rw [hlen1]; exact hi
    exact BlowupSeqLevelIso.hom_comp_blowupMorphism_eq_comp_iso_hom (blowupSeqLevelIsoOfLE hd i hiD.le)
      (BlowupSeqLevelIso.isoSucc hd hiD (blowupSeqLevelIsoOfLE hd i hiD.le))
      (BlowupSeqLevelIso.isoSucc_hom_comp_blowupMorphism hd hiD (blowupSeqLevelIsoOfLE hd i hiD.le))
  · intro i hi
    have hiD : i < D.length := by rw [hlen1]; exact hi
    exact BlowupSeqLevelIso.center_comap_iso_hom_eq hd hiD (blowupSeqLevelIsoOfLE hd i hiD.le)
end SequenceOfBlowups
end FunctorialResolution.EmbeddedResolution
