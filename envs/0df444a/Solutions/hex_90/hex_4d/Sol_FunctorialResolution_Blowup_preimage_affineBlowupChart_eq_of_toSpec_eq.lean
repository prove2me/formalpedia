-- Prove2me | solution 1 for FunctorialResolution.Blowup.preimage_affineBlowupChart_eq_of_toSpec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:57:45.328565+00:00
-- url     : https://prove2.me/submissions/835926a2-7ccb-412f-8df3-824332d2b7fa

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_04.hex_9c.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupChartPreimages
import Theorems.hex_88.hex_eb.Thm_FunctorialResolution_Blowup_comap_specIdealSheaf_ideal_eq_span
import Theorems.hex_b4.hex_85.Thm_FunctorialResolution_Blowup_mem_opensRange_affineBlowupChart_of_ideal_eq_span
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
namespace FunctorialResolution.Blowup
universe u
private theorem mem_preimage_affineBlowupChart_iff {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ affineBlowup I)
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)))
    (a : ↥I) (w : ↥W) :
    w ∈ h ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤) ↔
      ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
        ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)).ideal V =
          Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)} := by
  constructor
  · intro hw
    have hw' : w ∈ ((h ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤) : W.Opens) : Set ↥W) := hw
    obtain ⟨v, hv, hwV, hVle⟩ :=
      (W.isBasis_affineOpens).exists_subset_of_mem_open hw'
        (TopologicalSpace.Opens.isOpen (h ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤)))
    obtain ⟨V, hVmem, rfl⟩ := hv
    have hle : ((⟨V, hVmem⟩ : W.affineOpens) : W.Opens)
        ≤ h ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤) := SetLike.coe_subset_coe.mp hVle
    exact ⟨⟨V, hVmem⟩, hwV, comap_specIdealSheaf_ideal_eq_span I h a ⟨V, hVmem⟩ hle⟩
  · intro hex
    have hmem := mem_opensRange_affineBlowupChart_of_ideal_eq_span I h hcart w a hex
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem
end FunctorialResolution.Blowup
end
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.Blowup
universe u
namespace FunctorialResolution.Blowup
theorem _root_.solution {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ affineBlowup I)
    (he : h₁ ≫ AffineBlowup.toSpec I = h₂ ≫ AffineBlowup.toSpec I)
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap (h₁ ≫ AffineBlowup.toSpec I)))
    (a : ↥I) :
    h₁ ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤) = h₂ ⁻¹ᵁ (affineBlowupChart I a ''ᵁ ⊤) := by
  have hcart₂ : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap (h₂ ≫ AffineBlowup.toSpec I)) := by
    rw [← he]
    exact hcart
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro w
  have e1 := mem_preimage_affineBlowupChart_iff I h₁ hcart a w
  have e2 := mem_preimage_affineBlowupChart_iff I h₂ hcart₂ a w
  rw [he] at e1
  exact e1.trans e2.symm
end FunctorialResolution.Blowup
