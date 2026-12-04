-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.CompatibleBaseIsoAt.exists_iso_succ_blowupMorphism_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:28:57.393573+00:00
-- url     : https://prove2.me/submissions/17b6c6da-8349-4024-bc11-c2f274dd66d2

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_f1.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IdealSheafFlatComapInjective
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
import Theorems.hex_76.hex_4a.Thm_FunctorialResolution_EmbeddedResolution_CompatibleBaseIsoAt_center_comap_eq
import Theorems.hex_fb.hex_fe.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_exists_iso
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {W Y : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution
namespace CompatibleBaseIsoAt
theorem _root_.solution {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.schemeAt (i + 1) ≅ s₂.schemeAt (i + 1),
      e.hom ≫ s₂.transitionMapSucc i ≫ st.iso.inv = s₁.transitionMapSucc i := by
  have h2 := (hd.isBlowup_s₂ i hi).comp_iso_hom st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [CompatibleBaseIsoAt.center_comap_eq hd hi st] at h2
  exact (hd.isBlowup_s₁ i hi).exists_iso h2
end CompatibleBaseIsoAt
end FunctorialResolution.EmbeddedResolution
