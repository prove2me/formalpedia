-- Prove2me | solution 1 for GlobalTheory.NormOneVol.exists_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:28:25.551977+00:00
-- url     : https://prove2.me/submissions/df684da6-a8df-4c5a-9c6c-490df07dec52

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Theorems.hex_16.hex_b0.Thm_GlobalTheory_NormOneVol_eq_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable {E : Type} [Field E] [NumberField E]
open scoped nonZeroDivisors
namespace GlobalTheory.NormOneVol
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin 1 → E)) (h : Submodule.IsLattice E Λ) :
    ∃ I : (FractionalIdeal (𝓞 E)⁰ E)ˣ, ∀ y, y ∈ Λ ↔ y 0 ∈ (I : FractionalIdeal (𝓞 E)⁰ E) := by
  let I : FractionalIdeal (𝓞 E)⁰ E :=
    ⟨Λ.map (LinearMap.proj 0), FractionalIdeal.isFractional_of_fg (h.fg.map _)⟩
  have hI : ∀ y, y ∈ Λ ↔ y 0 ∈ I := by
    intro y
    refine ⟨fun hy => ⟨y, hy, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩
    have : y = z := by rw [eq_const y, eq_const z]; ext; exact hzy.symm
    rwa [this]
  have h0 : I ≠ 0 := by
    intro h0
    have h1 : (Λ : Set (Fin 1 → E)) ⊆ (⊥ : Submodule E (Fin 1 → E)) := by
      intro y hy
      have := (hI y).1 hy
      rw [h0, FractionalIdeal.mem_zero_iff] at this
      rw [eq_const y, this]; exact Submodule.zero_mem _
    have h2 := Submodule.span_le.2 h1
    rw [h.span_eq_top] at h2
    exact absurd (top_le_iff.1 h2) bot_ne_top
  exact ⟨Units.mk0 I h0, hI⟩
end GlobalTheory.NormOneVol
