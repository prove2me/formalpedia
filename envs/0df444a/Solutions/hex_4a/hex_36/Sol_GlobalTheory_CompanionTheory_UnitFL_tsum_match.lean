-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.tsum_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:46.227423+00:00
-- url     : https://prove2.me/submissions/039fb0a8-f1cb-44bf-a609-8b4e83df5e14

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
theorem _root_.solution {α β : Type*} (Rα : Set α) (Rβ : Set β) (T : Set β) (hT : T ⊆ Rβ) (φ : β → α)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (hφ : Set.InjOn φ T) (hm : ∀ t ∈ T, φ t ∈ Rα)
    (hf : ∀ a ∈ Rα, f a ≠ 0 → a ∈ φ '' T) (hg : ∀ b ∈ Rβ, g b ≠ 0 → b ∈ T)
    (hfg : ∀ t ∈ T, f (φ t) = g t) :
    ∑' a : Rα, f a = ∑' b : Rβ, g b := by
  have h1 : ∑' t : T, f (φ t) = ∑' a : Rα, f a := by
    refine Function.Injective.tsum_eq (g := fun t : T => (⟨φ t, hm t t.2⟩ : Rα))
      (f := fun a : Rα => f a) ?_ ?_
    · intro a b hab
      exact Subtype.ext (hφ a.2 b.2 (congrArg Subtype.val hab))
    · intro a ha
      obtain ⟨t, ht, e⟩ := hf a a.2 ha
      exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  have h2 : ∑' t : T, g t = ∑' b : Rβ, g b := by
    refine Function.Injective.tsum_eq (g := fun t : T => (⟨t, hT t.2⟩ : Rβ))
      (f := fun b : Rβ => g b) ?_ ?_
    · intro a b hab
      exact Subtype.ext (congrArg (fun x : Rβ => (x : β)) hab)
    · intro b hb
      exact ⟨⟨b, hg b b.2 hb⟩, rfl⟩
  rw [← h1, ← h2]
  exact tsum_congr fun t => hfg t t.2
end GlobalTheory.CompanionTheory.UnitFL
