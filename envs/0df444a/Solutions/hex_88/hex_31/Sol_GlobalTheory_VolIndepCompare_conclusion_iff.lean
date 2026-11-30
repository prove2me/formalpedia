-- Prove2me | solution 1 for GlobalTheory.VolIndepCompare.conclusion_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:00.951481+00:00
-- url     : https://prove2.me/submissions/3b73c9d3-0afc-4b89-b437-27d6019c583a

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureLatticeIndependence
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IsometryTransportFrames
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainIffImageHA
import Theorems.hex_72.hex_2b.Thm_GlobalTheory_VolIndepCompare_isFundamentalDomain_iff_image_HA
import Theorems.hex_5b.hex_d3.Thm_GlobalTheory_VolIndepCompare_conj_iff
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff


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
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M₁ M₂ : ℕ}
    (J₁ : Matrix (Fin M₁) (Fin M₁) E) (J₂ : Matrix (Fin M₂) (Fin M₂) E) (C : Matrix (Fin M₂) (Fin M₁) E)
    (V₁ : Measure (HA (AF F) σ J₁) → Prop) (V₂ : Measure (HA (AF F) σ J₂) → Prop) :
    (∃ Φ : HA (AF F) σ J₁ ≃ₜ* HA (AF F) σ J₂,
        GlobalTheory.IndefiniteRowSideFullHecke.SignatureLatticeIndependence.IsConjugationBy (AF F) σ J₁ J₂ C Φ ∧
        (∀ h : HA (AF F) σ J₁, HA.mat (AF F) σ J₁ h ∈ HFin (AF F) σ J₁ ↔
            HA.mat (AF F) σ J₂ (Φ h) ∈ HFin (AF F) σ J₂) ∧
        (∀ μ : Measure (HA (AF F) σ J₁), V₁ μ ↔ V₂ (μ.map Φ)) ∧
        ∀ μ : Measure (HA (AF F) σ J₁), V₁ μ → ∀ 𝓕 : Set (HA (AF F) σ J₁),
            IsFundamentalDomain (HFinIn (AF F) σ J₁) 𝓕 μ ↔
              IsFundamentalDomain (HFinIn (AF F) σ J₂) (Φ '' 𝓕) (μ.map Φ)) ↔
    (∃ φ : HA (AF F) σ J₁ ≃ₜ* HA (AF F) σ J₂,
        GlobalTheory.IndefiniteRowSideFullHecke.IsometryTransportFrames.IsConjBy σ J₁ J₂ C φ ∧
        (∀ h, h ∈ HFinIn (AF F) σ J₁ ↔ φ h ∈ HFinIn (AF F) σ J₂) ∧
        (∀ μ : Measure (HA (AF F) σ J₁), V₁ μ ↔ V₂ (μ.map φ)) ∧
        (∀ (μ : Measure (HA (AF F) σ J₁)) (𝓕 : Set (HA (AF F) σ J₁)),
          IsFundamentalDomain (HFinIn (AF F) σ J₁) 𝓕 μ ↔
            IsFundamentalDomain (HFinIn (AF F) σ J₂) (φ '' 𝓕) (μ.map φ))) := by
  constructor
  · rintro ⟨Φ, a, b, c, -⟩
    exact ⟨Φ, (conj_iff σ J₁ J₂ C Φ).1 a, b, c, isFundamentalDomain_iff_image_HA (AF F) σ J₁ J₂ Φ b⟩
  · rintro ⟨Φ, a, b, c, d⟩
    exact ⟨Φ, (conj_iff σ J₁ J₂ C Φ).2 a, b, c, fun μ _ => d μ⟩
end GlobalTheory.VolIndepCompare
