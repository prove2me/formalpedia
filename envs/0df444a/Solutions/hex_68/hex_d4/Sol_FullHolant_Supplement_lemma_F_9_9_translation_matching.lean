-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_9_translation_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:52:06.367145+00:00
-- url     : https://prove2.me/submissions/c3a16627-263d-4f0a-9522-44bcb1c095b5

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

theorem solution :
    (∀ p q t : Fin 3 → ZMod 2, p ≠ q → t ≠ p → t ≠ q →
      t + (p + q) ≠ p ∧ t + (p + q) ≠ q ∧ t + (p + q) ≠ t ∧ t + (p + q) + (p + q) = t) ∧
    (∀ t s h h' : Fin 3 → ZMod 2,
      (s = t ∧ s + h' = t + h) ∨ (s = t + h ∧ s + h' = t) → h' = h) := by
  have two : ∀ x : Fin 3 → ZMod 2, x + x = 0 := by
    intro x; funext i; simp only [Pi.add_apply, Pi.zero_apply]
    generalize x i = a; fin_cases a <;> decide
  have canc : ∀ a b : Fin 3 → ZMod 2, a + b + b = a := by
    intro a b; rw [add_assoc, two, add_zero]
  have key : ∀ a b c : Fin 3 → ZMod 2, a + b = c → a = c + b := by
    intro a b c h; rw [← h, canc]
  refine ⟨?_, ?_⟩
  · intro p q t hpq htp htq
    refine ⟨?_, ?_, ?_, canc t (p + q)⟩
    · intro h; apply htq
      have := key _ _ _ h
      rw [this, ← add_assoc, two, zero_add]
    · intro h; apply htp
      have := key _ _ _ h
      rw [this, add_comm p q, ← add_assoc, two, zero_add]
    · intro h; apply hpq
      have h2 : p + q = 0 := add_left_cancel (h.trans (add_zero t).symm)
      calc p = p + q + q := (canc p q).symm
        _ = q := by rw [h2, zero_add]
  · intro t s h h' hc
    rcases hc with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact add_left_cancel e
    · rw [add_assoc] at e
      have h2 : h + h' = 0 := add_left_cancel (e.trans (add_zero t).symm)
      calc h' = h + h + h' := by rw [two, zero_add]
        _ = h := by rw [add_assoc, h2, add_zero]
