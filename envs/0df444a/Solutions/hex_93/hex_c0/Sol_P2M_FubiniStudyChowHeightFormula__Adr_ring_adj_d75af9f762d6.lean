-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_ring_adj_d75af9f762d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:27:52.871044+00:00
-- url     : https://prove2.me/submissions/3b38847c-18b4-4dac-9d66-b7f4228d0ba9

import Mathlib
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Theorems.hex_2c.hex_4c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ring_trunc_a089fa128aa7
import Theorems.hex_75.hex_c7.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ring_poly_cb0cffa011a3
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (κ : DividedPowers I) (f : R →+* B) (δ : DividedPowers J) (h : ExtDP κ f δ) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ (A : Type) (_ : CommRing A) (a : B →+* A) (JA : Ideal A) (θ : DividedPowers JA) (y : A),
      IsDPMorphism δ θ a ∧ IsLev θ n ∧ ExtDP κ (a.comp f) θ ∧ y ∈ JA ∧
      ∀ (C : Type) [CommRing C] (L : Ideal C) (η : DividedPowers L), IsLev η n → ∀ g : B →+* C,
        IsDPMorphism δ η g → ∀ z ∈ L, ∃! G : A →+* C, IsDPMorphism θ η G ∧ G.comp a = g ∧ G y = z := by
  obtain ⟨A1, _, a1, JA1, θ1, y1, ha1, hext1, hy1, huniv1, huniq1⟩ := ring_poly κ f δ h
  obtain ⟨A2, _, a2, JA2, θ2, ha2, hlev, hext2, hsurj, huniv2⟩ := ring_trunc κ (a1.comp f) θ1 hext1 n hn
  have hmem : a2 y1 ∈ JA2 := ha2.1 (Ideal.mem_map_of_mem a2 hy1)
  refine ⟨A2, inferInstance, a2.comp a1, JA2, θ2, a2 y1, IsDPMorphism.comp θ2 ha2 ha1, hlev, ?_, hmem, ?_⟩
  · rw [RingHom.comp_assoc]
    exact hext2
  · intro C _ L η hη g hg z hz
    obtain ⟨G1, hG1, hG1a, hG1y⟩ := huniv1 C L η g hg z hz
    obtain ⟨G, hG, hGa⟩ := huniv2 C L η hη G1 hG1
    have hGy : G (a2 y1) = z := by
      rw [← RingHom.comp_apply, hGa, hG1y]
    refine ⟨G, ⟨hG, ?_, hGy⟩, ?_⟩
    · rw [← RingHom.comp_assoc, hGa, hG1a]
    · rintro G' ⟨hG', hG'a, hG'y⟩
      have e1 : ∀ (H : A2 →+* C) (m : ℕ), IsDPMorphism θ2 η H → H (a2 y1) = z →
          (H.comp a2) (θ1.dpow m y1) = η.dpow m z := by
        intro H m hH hHy
        rw [RingHom.comp_apply, ← ha2.2 y1 hy1, ← hH.2 _ hmem, hHy]
      have key : G'.comp a2 = G.comp a2 := by
        apply huniq1 C
        · rw [RingHom.comp_assoc, RingHom.comp_assoc, hG'a, ← RingHom.comp_assoc, hGa, hG1a]
        · intro m
          rw [e1 G' m hG' hG'y, e1 G m hG hGy]
      ext x
      obtain ⟨w, rfl⟩ := hsurj x
      exact RingHom.congr_fun key w
end FubiniStudyChowHeightFormula₂.Adr
