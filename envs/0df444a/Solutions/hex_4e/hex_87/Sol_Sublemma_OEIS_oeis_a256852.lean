-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a256852
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:12.886259+00:00
-- url     : https://prove2.me/submissions/d2a98e51-1df5-4375-915f-68d18a954f75

import Mathlib
import Definitions.hex_b9.hex_8b.Def_Sublemma_Rem_oeis_a256852

set_option autoImplicit false

open Problem

-- Problem: A256852, a(n) <= 2 (uniqueness of two-square representations of a prime).
-- Credit: @bnb9001

namespace OMA_A256852_Proof

open Problem

lemma ne_zero_of_sq_add {p x y : ℕ} (hp : p.Prime) (h : x ^ 2 + y ^ 2 = p) : x ≠ 0 := by
  rintro rfl
  subst h
  exact Nat.Prime.not_prime_pow' (x := y) (n := 2) (by decide) (by simpa using hp)

-- `(x u + y v) (x v + y u) = p (u v + x y)`, so `p` divides one factor; each factor is positive
-- and at most `p` (`(x u + y v)^2 + (x v - y u)^2 = p^2`), hence equals `p`, forcing equality.
lemma two_sq_unique {p x y u v : ℕ} (hp : p.Prime) (h1 : x ^ 2 + y ^ 2 = p) (h2 : u ^ 2 + v ^ 2 = p) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have H1 : (x : ℤ) ^ 2 + y ^ 2 = p := by exact_mod_cast h1
  have H2 : (u : ℤ) ^ 2 + v ^ 2 = p := by exact_mod_cast h2
  have hx := ne_zero_of_sq_add hp h1
  have key : ∀ u v : ℕ, (u : ℤ) ^ 2 + v ^ 2 = p → u ≠ 0 → (p : ℤ) ∣ x * u + y * v →
      x = u ∧ y = v := by
    intro u v H2 hu hd
    have hX : (0 : ℤ) < x * u + y * v := by
      have := Nat.mul_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hu)
      exact_mod_cast (show 0 < x * u + y * v by omega)
    have hle := Int.le_of_dvd hX hd
    have : (x : ℤ) * u + y * v = p := by nlinarith [sq_nonneg ((x : ℤ) * v - y * u)]
    have h3 : ((x : ℤ) - u) ^ 2 = 0 := by nlinarith [sq_nonneg ((x : ℤ) - u), sq_nonneg ((y : ℤ) - v)]
    have h4 : ((y : ℤ) - v) ^ 2 = 0 := by nlinarith [sq_nonneg ((x : ℤ) - u), sq_nonneg ((y : ℤ) - v)]
    simp [sub_eq_zero] at h3 h4
    exact ⟨h3, h4⟩
  have hd : (p : ℤ) ∣ (x * u + y * v) * (x * v + y * u) :=
    ⟨u * v + x * y, by linear_combination (u : ℤ) * v * H1 + (x : ℤ) * y * H2⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact .inl (key u v H2 (ne_zero_of_sq_add hp h2) h)
  · exact .inr (key v u (by linarith) (ne_zero_of_sq_add hp ((add_comm _ _).trans h2)) h)

lemma count_le_two {p : ℕ} (hp : p.Prime) : count p ≤ 2 := by
  unfold count
  set S := (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun ab => ab.1 ^ 2 + ab.2 ^ 4 = p) with hS
  rcases S.eq_empty_or_nonempty with h | ⟨⟨a0, b0⟩, h0⟩
  · rw [h]; simp
  · have h0' : a0 ^ 2 + (b0 ^ 2) ^ 2 = p := by
      rw [hS, Finset.mem_filter] at h0; rw [← pow_mul]; exact h0.2
    have hsub : S ⊆ {(a0, b0), (b0 ^ 2, Nat.sqrt a0)} := by
      rintro ⟨a, b⟩ hab
      rw [hS, Finset.mem_filter] at hab
      have hab' : a ^ 2 + (b ^ 2) ^ 2 = p := by rw [← pow_mul]; exact hab.2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases two_sq_unique hp hab' h0' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        exact ⟨ha, Nat.pow_left_injective (by norm_num) hb⟩
      · right
        refine ⟨ha, ?_⟩
        rw [← hb, Nat.sqrt_eq']
    calc S.card ≤ ({(a0, b0), (b0 ^ 2, Nat.sqrt a0)} : Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

end OMA_A256852_Proof

open OMA_A256852_Proof Problem in
theorem solution : ∀ n : ℕ, 1 ≤ n → a n ≤ 2 :=
  fun n _ => count_le_two (Nat.prime_nth_prime _)
