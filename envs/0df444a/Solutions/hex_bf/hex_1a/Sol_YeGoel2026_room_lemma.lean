-- Prove2me | solution 1 for YeGoel2026.room_lemma
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:26:35.69274+00:00
-- url     : https://prove2.me/submissions/37478c82-138f-4738-9c66-27ef3660270e

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib
namespace YeGoel2026

theorem _root_.solution {n : ℕ} (x μ : Fin n → ℝ) (q : ℝ) (hx : Monotone x)
    (c c₁ c₂ : Fin n) (h₁ : (c₁ : ℕ) = c + 1) (h₂ : (c₂ : ℕ) = c + 2)
    (hchain : ∀ a b : Fin n, (a : ℕ) + 1 < b → |x a - x b| ≤ 1 → a = c ∧ b = c₂)
    (hm0 : μ c = 1) (hm1 : μ c₁ = 2 * q) (hm2 : μ c₂ = 1)
    (hs : |x c - x c₂| ≤ 1) :
    cutTension x μ ((c : ℕ) + 1) + cutTension x μ ((c : ℕ) + 2) = (2 * q + 2) * (x c₂ - x c) := by
  have hc1 : x c ≤ x c₁ := hx (Fin.le_iff_val_le_val.mpr (by omega))
  have hc2 : x c₁ ≤ x c₂ := hx (Fin.le_iff_val_le_val.mpr (by omega))
  have hs02 : x c₂ - x c ≤ 1 := by
    have := hs; rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this; exact this
  have s01 : |x c - x c₁| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have s12 : |x c₁ - x c₂| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have key : ∀ a b : Fin n, |x a - x b| ≤ 1 → (a:ℕ) < b → ((a:ℕ) + 1 = b ∨ (a = c ∧ b = c₂)) := by
    intro a b hab hlt
    by_cases h : (a:ℕ) + 1 < b
    · exact Or.inr (hchain a b h hab)
    · left; omega
  have F1 : cutTension x μ ((c:ℕ)+1) = μ c * μ c₁ * |x c - x c₁| + μ c * μ c₂ * |x c - x c₂| := by
    unfold cutTension
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_add c₁ c₂]
      · rw [if_pos ⟨by omega, by omega, s01⟩, if_pos ⟨by omega, by omega, hs⟩]
      · intro h; have := congrArg Fin.val h; omega
      · intro b _ hb
        rw [if_neg]; rintro ⟨-, h2, h3⟩
        rcases key c b h3 (by omega) with h | ⟨-, h⟩
        · exact hb.1 (Fin.ext (by omega))
        · exact hb.2 h
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _
      rw [if_neg]; rintro ⟨h1, h2, h3⟩
      rcases key a b h3 (by omega) with h | ⟨h, -⟩
      · exact ha (Fin.ext (by omega))
      · exact ha h
    · intro h; exact absurd (Finset.mem_univ _) h
  have F2 : cutTension x μ ((c:ℕ)+2) = μ c * μ c₂ * |x c - x c₂| + μ c₁ * μ c₂ * |x c₁ - x c₂| := by
    unfold cutTension
    rw [Finset.sum_eq_add c c₁]
    · rw [Finset.sum_eq_single c₂, Finset.sum_eq_single c₂]
      · rw [if_pos ⟨by omega, by omega, hs⟩, if_pos ⟨by omega, by omega, s12⟩]
      all_goals try (intro h; exact absurd (Finset.mem_univ _) h)
      all_goals (intro b _ hb; rw [if_neg]; rintro ⟨h1, h2, h3⟩; rcases key _ b h3 (by omega) with h | ⟨-, h⟩ <;> [exact hb (Fin.ext (by omega)); exact hb h])
    · intro h; have := congrArg Fin.val h; omega
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _
      rw [if_neg]; rintro ⟨h1, h2, h3⟩
      rcases key a b h3 (by omega) with h | ⟨h, -⟩
      · exact ha.2 (Fin.ext (by omega))
      · exact ha.1 h
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [F1, F2, abs_of_nonpos (by linarith : x c - x c₁ ≤ 0), abs_of_nonpos (by linarith : x c - x c₂ ≤ 0),
    abs_of_nonpos (by linarith : x c₁ - x c₂ ≤ 0), hm0, hm1, hm2]; ring

end YeGoel2026

