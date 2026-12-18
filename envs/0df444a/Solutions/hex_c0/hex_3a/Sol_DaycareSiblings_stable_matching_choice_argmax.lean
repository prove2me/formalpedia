-- Prove2me | solution 1 for DaycareSiblings.stable_matching_choice_argmax
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:14.633475+00:00
-- url     : https://prove2.me/submissions/e3389461-103b-40c1-ad8c-8bc6410907da

import Mathlib
import Definitions.hex_ed.hex_c3.Def_DaycareSiblings_Market

open DaycareSiblings DaycareSiblings.Market

theorem solution {D C F : Type*} [DecidableEq D] (M : Market D C F)
    (u : ∀ f : F, (M.Kids f → D) → ℝ) (hstrict : ∀ f, Function.Injective (u f))
    (μ : C → D) (hstable : M.IsStable (M.prefOfUtility u) μ) (f : F) :
    ((∀ c : M.Kids f, c.1 ∈ M.applying → M.score c.1 < 0 →
        (M.cellCount μ (μ c.1) (M.grade c.1) : ℕ∞) = M.capacity (μ c.1) (M.grade c.1)) →
      M.familyTuple μ f ∈ M.choiceSet μ f) ∧
      ∀ δ ∈ M.choiceSet μ f, δ ≠ M.familyTuple μ f → u f δ < u f (M.familyTuple μ f) := by
  refine ⟨fun hneg => ⟨fun c hc => ?_, fun c hc => ?_⟩, fun δ hδ hne => ?_⟩
  · exact hstable.1.1.1 c.1 hc
  · show M.cutoff μ (μ c.1) (M.grade c.1) ≤ ((M.score c.1 : ℝ) : WithTop ℝ)
    unfold Market.cutoff
    split_ifs with hfull
    · apply Finset.inf_le
      simp [hc]
    · by_cases hs : M.score c.1 < 0
      · exact absurd (hneg c hc hs) hfull
      · push Not at hs
        exact_mod_cast hs
  · have hnb := hstable.2 f δ
    have hle : ¬ u f (M.familyTuple μ f) < u f δ := fun h => hnb ⟨h, hδ⟩
    push Not at hle
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (hstrict f h) hne
