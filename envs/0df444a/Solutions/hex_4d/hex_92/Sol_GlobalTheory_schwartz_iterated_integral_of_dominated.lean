-- Prove2me | solution 1 for GlobalTheory.schwartz_iterated_integral_of_dominated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:40:45.024972+00:00
-- url     : https://prove2.me/submissions/b553a2b5-8650-436f-96c8-1ada15ce49be

import Mathlib
import Definitions.hex_d0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExists
import Theorems.hex_10.hex_27.Thm_GlobalTheory_mul_norm_integral_le_of_mul_norm_le
import Theorems.hex_a1.hex_06.Thm_GlobalTheory_schwartz_integral_of_dominated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {α β : Type} [MeasurableSpace α]
    [MeasurableSpace β] (μα : Measure α) (μβ : Measure β) (Fm : α → β → SchwartzMap V ℂ),
    (∀ (m : ℕ) (t : V) (k : α), AEStronglyMeasurable (fun l => iteratedFDeriv ℝ m (Fm k l) t) μβ) →
    (∀ (m : ℕ) (t : V), AEStronglyMeasurable (fun k => ∫ l, iteratedFDeriv ℝ m (Fm k l) t ∂μβ) μα) →
    (∀ n m : ℕ, ∃ Bd : α → β → ℝ, (∀ k, Integrable (Bd k) μβ) ∧
      Integrable (fun k => ∫ l, Bd k l ∂μβ) μα ∧
      ∀ k l t, ‖t‖ ^ n * ‖iteratedFDeriv ℝ m (Fm k l) t‖ ≤ Bd k l) →
    ∃ g : SchwartzMap V ℂ, ∀ t, g t = ∫ k, ∫ l, Fm k l t ∂μβ ∂μα := by
  intro V _ _ α β _ _ μα μβ Fm h1 h2 hb
  have hin : ∀ k, ∃ g : SchwartzMap V ℂ, (∀ t, g t = ∫ l, Fm k l t ∂μβ) ∧
      ∀ m t, iteratedFDeriv ℝ m g t = ∫ l, iteratedFDeriv ℝ m (Fm k l) t ∂μβ := by
    intro k
    refine schwartz_integral_of_dominated μβ (Fm k) (fun m t => h1 m t k) fun n m => ?_
    obtain ⟨Bd, hBi, -, hB⟩ := hb n m
    exact ⟨Bd k, hBi k, fun l t => hB k l t⟩
  choose g hg0 hg using hin
  obtain ⟨h, hh0, -⟩ := schwartz_integral_of_dominated μα g
    (fun m t => by
      have : (fun k => iteratedFDeriv ℝ m (g k) t) =
          fun k => ∫ l, iteratedFDeriv ℝ m (Fm k l) t ∂μβ := by
        funext k; exact hg k m t
      rw [this]; exact h2 m t)
    (fun n m => by
      obtain ⟨Bd, hBi, hBi2, hB⟩ := hb n m
      refine ⟨fun k => ∫ l, Bd k l ∂μβ, hBi2, fun k t => ?_⟩
      rw [hg k m t]
      exact mul_norm_integral_le_of_mul_norm_le μβ _ (Bd k) _ (by positivity) (hBi k)
        fun l => hB k l t)
  exact ⟨h, fun t => by rw [hh0]; simp only [hg0]⟩
end GlobalTheory
