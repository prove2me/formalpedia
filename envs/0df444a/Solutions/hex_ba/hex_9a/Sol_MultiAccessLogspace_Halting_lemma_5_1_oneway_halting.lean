-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_1_oneway_halting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:42:09.953085+00:00
-- url     : https://prove2.me/submissions/ab789540-989f-42fa-9651-89d9b9446ddd

import Mathlib

theorem solution {Q : Type} [Fintype Q] (δ : Q → Bool → Q) (q₀ : Q) (H : Set Q)
    (hhalt : ∀ (ω : ℕ → Bool) (s : ℕ → Q), s 0 = q₀ → (∀ t, s (t + 1) = δ (s t) (ω t)) →
      ∃ t, s t ∈ H) :
    ∀ (ω : ℕ → Bool) (s : ℕ → Q), s 0 = q₀ → (∀ t, s (t + 1) = δ (s t) (ω t)) →
      ∃ t ≤ Fintype.card Q, s t ∈ H := by
  intro ω s h0 hs
  by_contra hne
  push Not at hne
  -- pigeonhole on the first card Q + 1 states
  obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin (Fintype.card Q + 1), a ≠ b ∧ s a = s b := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (fun a : Fin (Fintype.card Q + 1) => s a) :=
      fun a b h => by by_contra hne'; exact hcon a b hne' h
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  -- order them
  obtain ⟨i, j, hij, hjle, hsij⟩ : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card Q ∧ s i = s j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, Nat.lt_succ_iff.mp b.2, heq⟩
    · exact ⟨b, a, h, Nat.lt_succ_iff.mp a.2, heq.symm⟩
  set p := j - i with hp
  have hp0 : 0 < p := by omega
  let g : ℕ → ℕ := fun t => if t < j then t else i + (t - i) % p
  have hg_lt : ∀ t, g t < j := by
    intro t; simp only [g]; split_ifs with h
    · exact h
    · have := Nat.mod_lt (t - i) hp0; omega
  have hstep : ∀ t, s (g (t + 1)) = s (g t + 1) := by
    intro t
    simp only [g]
    by_cases h1 : t + 1 < j
    · rw [if_pos h1, if_pos (by omega)]
    · by_cases h2 : t + 1 = j
      · rw [if_neg h1, if_pos (by omega)]
        have : (t + 1 - i) % p = 0 := by rw [show t + 1 - i = p by omega]; exact Nat.mod_self p
        rw [this, add_zero, show t + 1 = j from h2]; exact hsij
      · rw [if_neg h1, if_neg (by omega)]
        have hm := Nat.mod_lt (t - i) hp0
        have key : (t + 1 - i) % p = ((t - i) % p + 1) % p := by
          rw [show t + 1 - i = (t - i) + 1 by omega, Nat.add_mod, Nat.add_mod ((t - i) % p) 1 p,
            Nat.mod_mod]
        by_cases h3 : (t - i) % p + 1 < p
        · rw [key, Nat.mod_eq_of_lt h3]; ring_nf
        · have h4 : (t - i) % p + 1 = p := by omega
          rw [key, h4, Nat.mod_self, add_zero, show i + (t - i) % p + 1 = j by omega]
          exact hsij
  obtain ⟨t, ht⟩ := hhalt (fun t => ω (g t)) (fun t => s (g t))
    (by simp only [g]; rw [if_pos (by omega)]; exact h0)
    (fun t => by rw [hstep t, hs])
  exact hne (g t) (by have := hg_lt t; omega) ht
