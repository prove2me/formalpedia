-- Prove2me | solution 1 for IDPDilation.lemma_17_truncation_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:13.337489+00:00
-- url     : https://prove2.me/submissions/611bc3b7-cfe5-46f4-bc6b-6cb7128cb4f3

import Mathlib

theorem solution {n : ℕ} (F : Set (Fin n → ℤ)) (f : Fin n → ℤ → ℝ)
    (hinf : ∀ B : ℝ, ∃ x ∈ F, ∑ j, f j (x j) < B) :
    ∀ B : ℝ, ∃ l₀ : ℝ, ∀ l ≤ l₀, ∃ x ∈ F, ∑ j, max l (f j (x j)) < B := by
  intro B
  obtain ⟨x, hxF, hx⟩ := hinf B
  refine ⟨-∑ j, |f j (x j)|, fun l hl => ⟨x, hxF, ?_⟩⟩
  have heq : ∀ j, max l (f j (x j)) = f j (x j) := by
    intro j
    apply max_eq_right
    have h1 : |f j (x j)| ≤ ∑ j', |f j' (x j')| :=
      Finset.single_le_sum (f := fun j' => |f j' (x j')|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 := neg_abs_le (f j (x j))
    linarith
  simp only [heq]
  exact hx
