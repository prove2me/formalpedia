-- Prove2me | solution 1 for ProperEqExtensive.Sec5.km_rearrangement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:58:53.595122+00:00
-- url     : https://prove2.me/submissions/03fbb417-4bc0-40ad-a578-82ab166c3d26

import Mathlib

namespace ProperEqExtensive.KMR

lemma pow_lt_iff (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (i j : ℕ) : ε ^ i < ε ^ j ↔ j < i :=
  pow_lt_pow_iff_right_of_lt_one₀ hε0 hε1

theorem main {α : Type} [Fintype α] (u : α → ℝ)
    (ρ ρ' : α ≃ Fin (Fintype.card α)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : ∀ a b, u b < u a → ρ a < ρ b) :
    ∑ a, ε ^ (ρ' a : ℕ) * u a ≤ ∑ a, ε ^ (ρ a : ℕ) * u a ∧
      ((∃ a b, u b < u a ∧ ρ' b < ρ' a) →
        ∑ a, ε ^ (ρ' a : ℕ) * u a < ∑ a, ε ^ (ρ a : ℕ) * u a) := by
  set g : α → ℝ := fun a => ε ^ (ρ a : ℕ) with hg
  set σ : Equiv.Perm α := ρ'.trans ρ.symm with hσ
  have hgσ : ∀ a, g (σ a) = ε ^ (ρ' a : ℕ) := by
    intro a; simp [hg, hσ]
  have hmono : Monovary u g := by
    intro a b hab
    simp only [hg] at hab
    rw [pow_lt_iff ε hε0 hε1] at hab
    by_contra h
    push_neg at h
    have h2 : ρ a < ρ b := hρ a b h
    have h3 : (ρ a : ℕ) < ρ b := h2
    omega
  have hsum : ∀ (f : α → ℝ), ∑ a, ε ^ (ρ' a : ℕ) * f a = ∑ a, f a * g (σ a) := by
    intro f; apply Finset.sum_congr rfl; intro a _; rw [hgσ, mul_comm]
  have hsum2 : ∑ a, ε ^ (ρ a : ℕ) * u a = ∑ a, u a * g a := by
    apply Finset.sum_congr rfl; intro a _; rw [mul_comm]
  refine ⟨?_, fun ⟨a, b, hu, hr⟩ => ?_⟩
  · rw [hsum, hsum2]; exact hmono.sum_mul_comp_perm_le_sum_mul
  · rw [hsum, hsum2]
    apply (hmono.sum_mul_comp_perm_lt_sum_mul_iff).2
    intro hm
    have h1 : (g ∘ σ) a < (g ∘ σ) b := by
      simp only [Function.comp, hgσ]
      rw [pow_lt_iff ε hε0 hε1]; exact hr
    have := hm h1
    linarith

end ProperEqExtensive.KMR

theorem solution {α : Type} [Fintype α] (u : α → ℝ)
    (ρ ρ' : α ≃ Fin (Fintype.card α)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : ∀ a b, u b < u a → ρ a < ρ b) :
    ∑ a, ε ^ (ρ' a : ℕ) * u a ≤ ∑ a, ε ^ (ρ a : ℕ) * u a ∧
      ((∃ a b, u b < u a ∧ ρ' b < ρ' a) →
        ∑ a, ε ^ (ρ' a : ℕ) * u a < ∑ a, ε ^ (ρ a : ℕ) * u a) :=
  ProperEqExtensive.KMR.main u ρ ρ' ε hε0 hε1 hρ
