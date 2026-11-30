-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.not_typeU_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:00:21.983483+00:00
-- url     : https://prove2.me/submissions/a7fd39df-f19d-4e8d-9f06-0b4cba3dbc1d

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {E Lc Kf : Type} [Field E] [Field Lc] [Field Kf] (cj : E →+* E) (b : E) (z : ℂ)
    (hz : z ≠ 0) (hzi : starRingEnd ℂ z = -z)
    (hcj : ∀ (φ : E →+* ℂ) (x : E), φ (cj x) = starRingEnd ℂ (φ x))
    (embK : Lc →+* Kf) (embC : Lc →+* ℂ) (σ : E →+* Kf)
    (h1 : (∀ x, ∃ y, embK y = σ x) ∧ ∃ φ : E →+* ℂ, φ b = z ∧ ∀ x y, embK y = σ x → embC y = φ x)
    (h2 : ∃ φ : E →+* ℂ, φ b = z ∧ ∀ x y, embK y = σ (cj x) → embC y = φ x) : False := by
  obtain ⟨hsurj, φ, hφb, hφ⟩ := h1
  obtain ⟨φ', hφ'b, hφ'⟩ := h2
  obtain ⟨y, hy⟩ := hsurj (cj b)
  have e : z = -z := by
    calc z = φ' b := hφ'b.symm
      _ = embC y := (hφ' b y hy).symm
      _ = φ (cj b) := hφ (cj b) y hy
      _ = starRingEnd ℂ (φ b) := hcj φ b
      _ = starRingEnd ℂ z := by rw [hφb]
      _ = -z := hzi
  exact hz (by linear_combination e / 2)
end Formalism.MainNotions.EmbeddingTypes
