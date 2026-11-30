-- Prove2me | solution 1 for GlobalTheory.VolIndepCompare.isFundamentalDomain_iff_image_HA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:11:36.964709+00:00
-- url     : https://prove2.me/submissions/3c145f5b-3d25-4ec8-af8e-2e17a59cc2b1

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureLatticeIndependence
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IsometryTransportFrames
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainIffImageHA
import Theorems.hex_2c.hex_fe.Thm_GlobalTheory_VolIndepCompare_isFundamentalDomain_iff_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolIndepCompare
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.VolIndepCompare
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R]
    [Algebra F R] [TopologicalSpace R] (σ : E →ₐ[F] E) {M₁ M₂ : ℕ} (J₁ : Matrix (Fin M₁) (Fin M₁) E)
    (J₂ : Matrix (Fin M₂) (Fin M₂) E) (φ : HA R σ J₁ ≃ₜ* HA R σ J₂)
    (hΓ : ∀ h, h ∈ HFinIn R σ J₁ ↔ φ h ∈ HFinIn R σ J₂) (μ : Measure (HA R σ J₁)) (𝓕 : Set (HA R σ J₁)) :
    IsFundamentalDomain (HFinIn R σ J₁) 𝓕 μ ↔ IsFundamentalDomain (HFinIn R σ J₂) (φ '' 𝓕) (μ.map φ) := by
  have : BorelSpace (HA R σ J₁) := ⟨rfl⟩
  have : BorelSpace (HA R σ J₂) := ⟨rfl⟩
  exact isFundamentalDomain_iff_image (G₁ := HA R σ J₁) (G₂ := HA R σ J₂) φ.toMulEquiv
    φ.continuous.measurable φ.symm.continuous.measurable (HFinIn R σ J₁) (HFinIn R σ J₂) hΓ μ 𝓕
end GlobalTheory.VolIndepCompare
