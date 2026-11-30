-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.exists_doubleCoset_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:02.282886+00:00
-- url     : https://prove2.me/submissions/70b0397b-0c6a-4e3b-87b1-f4b8a4a29658

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {G : Type*} [Group G] (H K : Subgroup G) (A : Set G)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, (∃ h ∈ H, ∃ κ ∈ K, a' = h * a * κ) → a = a') :
    ∃ R : Set G, A ⊆ R ∧ (∀ g, ∃ r ∈ R, ∃ h ∈ H, ∃ κ ∈ K, g = h * r * κ) ∧
      (∀ r ∈ R, ∀ r' ∈ R, (∃ h ∈ H, ∃ κ ∈ K, r' = h * r * κ) → r = r') := by
  classical
  let s : Setoid G :=
    { r := fun a b => ∃ h ∈ H, ∃ κ ∈ K, b = h * a * κ
      iseqv := ⟨fun a => ⟨1, H.one_mem, 1, K.one_mem, by simp⟩,
        fun {a b} ⟨h, hh, κ, hκ, e⟩ => ⟨h⁻¹, H.inv_mem hh, κ⁻¹, K.inv_mem hκ, by rw [e]; group⟩,
        fun {a b c} ⟨h, hh, κ, hκ, e⟩ ⟨h', hh', κ', hκ', e'⟩ =>
          ⟨h' * h, H.mul_mem hh' hh, κ * κ', K.mul_mem hκ hκ', by rw [e', e]; group⟩⟩ }
  let f : Quotient s → G := fun q =>
    if hq : ∃ a ∈ A, (Quotient.mk s a) = q then hq.choose else q.out
  have hf : ∀ q, Quotient.mk s (f q) = q := by
    intro q
    by_cases hq : ∃ a ∈ A, (Quotient.mk s a) = q
    · simp only [f, dif_pos hq]; exact hq.choose_spec.2
    · simp only [f, dif_neg hq]; exact Quotient.out_eq q
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · intro a ha
    have hq : ∃ a' ∈ A, Quotient.mk s a' = Quotient.mk s a := ⟨a, ha, rfl⟩
    refine ⟨Quotient.mk s a, ?_⟩
    simp only [f, dif_pos hq]
    exact hA _ hq.choose_spec.1 _ ha (Quotient.exact hq.choose_spec.2)
  · intro g
    exact ⟨f (Quotient.mk s g), ⟨_, rfl⟩, Quotient.exact (hf (Quotient.mk s g))⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hr
    have : q = q' := by
      rw [← hf q, ← hf q']
      exact Quotient.sound hr
    rw [this]
end GlobalTheory.CompanionTheory.UnitFL
