-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_4_9_chain_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:19.089041+00:00
-- url     : https://prove2.me/submissions/59345fe2-aa44-4e96-9d27-4c646c70cc74

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

theorem solution {α β : Type} [Fintype α] [Fintype β]
    (g : α → ℂ) (h : β → ℂ) (C : α → α → β → ℂ) (ρ : ℂ)
    (hC : ∀ (p : α) (y : β), ∑ a : α, g a * C a p y = ρ * g p * h y)
    (chain : (k : ℕ) → α → (Fin k → β) → ℂ)
    (h0 : ∀ (p : α) (Y : Fin 0 → β), chain 0 p Y = g p)
    (hS : ∀ (k : ℕ) (p : α) (Y : Fin (k + 1) → β),
      chain (k + 1) p Y = ∑ q : α, chain k q (Fin.init Y) * C q p (Y (Fin.last k))) :
    (∀ (k : ℕ) (p : α) (Y : Fin k → β), chain k p Y = ρ ^ k * g p * ∏ i, h (Y i)) ∧
    (∀ (k : ℕ) (J : α → ℂ) (Ω : (Fin k → β) → ℂ),
      ∑ Y : Fin k → β, Ω Y * ∑ p : α, J p * chain k p Y =
        ρ ^ k * (∑ p : α, J p * g p) * ∑ Y : Fin k → β, Ω Y * ∏ i, h (Y i)) := by
  have main : ∀ (k : ℕ) (p : α) (Y : Fin k → β), chain k p Y = ρ ^ k * g p * ∏ i, h (Y i) := by
    intro k
    induction k with
    | zero => intro p Y; rw [h0]; simp
    | succ k ih =>
      intro p Y
      rw [hS]
      simp_rw [ih]
      have : ∀ q : α, ρ ^ k * g q * (∏ i, h (Fin.init Y i)) * C q p (Y (Fin.last k)) =
          (ρ ^ k * (∏ i, h (Fin.init Y i))) * (g q * C q p (Y (Fin.last k))) := by
        intro q; ring
      simp_rw [this]
      rw [← Finset.mul_sum, hC, Fin.prod_univ_castSucc]
      simp only [Fin.init]
      ring
  refine ⟨main, ?_⟩
  intro k J Ω
  simp_rw [main]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Y _
  have : ∀ p : α, J p * (ρ ^ k * g p * ∏ i, h (Y i)) = (ρ ^ k * (∏ i, h (Y i))) * (J p * g p) := by
    intro p; ring
  simp_rw [this]
  rw [← Finset.mul_sum]
  ring
