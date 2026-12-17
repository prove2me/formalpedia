-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a032908
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:09:52.535638+00:00
-- url     : https://prove2.me/submissions/a69d714e-9ebe-4e0e-8708-f3e2b0d45f1c

import Mathlib
import Definitions.hex_8e.hex_f4.Def_Sublemma_Rem_oeis_a032908

set_option autoImplicit false

open Problem

/-!
Proof of the classification of the positive solutions of `a * b ∣ (a + b) * (a + b + 1)`
(conjecture of Robert Israel recorded in OEIS A032908 and A101265), by Vieta jumping.

Write `(a + b) * (a + b + 1) = k * a * b`. For fixed `a` and `k` this is a quadratic in `b` whose
two roots have sum `(k - 2) * a - 1` and product `a * (a + 1)`. If `a < b`, the other root `b'`
satisfies `0 < b' ≤ a`, so every solution descends to a solution with `a = b`, and those are
`(1, 1)` (with `k = 6`) and `(2, 2)` (with `k = 5`). Climbing back up, the chain through `(1, 1)`
obeys `x' = 4 * x - x'' - 1`, which is A101265, and the chain through `(2, 2)` obeys
`x' = 3 * x - x'' - 1`, which is A032908.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace Problem

-- Vieta-jumping argument and lemma structure from the merged proof by @chambersmason; this
-- version shares the `x = y` case (`small`) between the descent and the main theorem.

lemma A101265_step (m : ℕ) :
    A101265 (m + 3) = 4 * A101265 (m + 2) - A101265 (m + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [A101265]; linarith

lemma A032908_step (m : ℕ) :
    A032908 (m + 2) = 3 * A032908 (m + 1) - A032908 m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [A032908]; linarith

lemma A101265_inv (m : ℕ) :
    (A101265 (m + 1) + A101265 (m + 2)) * (A101265 (m + 1) + A101265 (m + 2) + 1) =
      6 * A101265 (m + 1) * A101265 (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [A101265_step]; linear_combination ih

lemma A032908_inv (m : ℕ) :
    (A032908 m + A032908 (m + 1)) * (A032908 m + A032908 (m + 1) + 1) =
      5 * A032908 m * A032908 (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [A032908_step]; linear_combination ih

/-- A solution with `x = y` has `x ∣ 2`. -/
lemma small (x k : ℤ) (hx : 0 < x) (E : (x + x) * (x + x + 1) = k * x * x) : x = 1 ∨ x = 2 := by
  have := Int.le_of_dvd two_pos ⟨k - 4, mul_left_cancel₀ hx.ne' (by linear_combination E)⟩
  omega

/-- Vieta jumping: a solution `x < y` is a pair of consecutive terms of one of the sequences. -/
lemma descent : ∀ N : ℕ, ∀ x y k : ℤ, 0 < x → x < y → y ≤ N →
    (x + y) * (x + y + 1) = k * x * y →
    (∃ m : ℕ, x = A101265 (m + 1) ∧ y = A101265 (m + 2)) ∨
      (∃ m : ℕ, x = A032908 (m + 1) ∧ y = A032908 (m + 2)) := by
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro x y k hx hxy hy E
    -- the other root of the quadratic in `y`
    obtain ⟨y', hy'⟩ : ∃ y', y' = (k - 2) * x - 1 - y := ⟨_, rfl⟩
    have hprod : y * y' = x * (x + 1) := by rw [hy']; linear_combination -E
    have hy'pos : 0 < y' := by nlinarith
    have E' : (y' + x) * (y' + x + 1) = k * y' * x := by rw [hy']; linear_combination E
    have hne : y' * x ≠ 0 := (mul_pos hy'pos hx).ne'
    rcases (show y' ≤ x by nlinarith).lt_or_eq with hlt | rfl
    · rcases ih y' x k hy'pos hlt (by omega) E' with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
      · have hk : k = 6 := mul_right_cancel₀ hne (by linear_combination A101265_inv m - E')
        subst hk
        exact .inl ⟨m + 1, rfl, by rw [A101265_step]; linarith⟩
      · have hk : k = 5 := mul_right_cancel₀ hne (by linear_combination A032908_inv (m + 1) - E')
        subst hk
        exact .inr ⟨m + 1, rfl, by rw [A032908_step]; linarith⟩
    · rcases small y' k hx E' with rfl | rfl
      · exact .inl ⟨0, rfl, by simp [A101265]; linarith⟩
      · exact .inr ⟨0, rfl, by simp [A032908]; linarith⟩

end Problem

open Problem in
theorem solution : ∀ a b : ℤ, 0 < a → 0 < b →
    (a * b ∣ (a + b) * (a + b + 1) ↔
      (a = 1 ∧ b = 1) ∨
      (∃ n : ℕ, 1 ≤ n ∧
        ((a = A101265 n ∧ b = A101265 (n + 1)) ∨ (a = A101265 (n + 1) ∧ b = A101265 n))) ∨
      (∃ n : ℕ,
        (a = A032908 n ∧ b = A032908 (n + 1)) ∨ (a = A032908 (n + 1) ∧ b = A032908 n))) := by
  intro x y hx hy
  constructor
  · rintro ⟨k, hk⟩
    have E : (x + y) * (x + y + 1) = k * x * y := by linear_combination hk
    rcases lt_trichotomy x y with h | rfl | h
    · rcases descent y.toNat x y k hx h (Int.self_le_toNat y) E with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
      · exact .inr (.inl ⟨m + 1, by omega, .inl ⟨h1, h2⟩⟩)
      · exact .inr (.inr ⟨m + 1, .inl ⟨h1, h2⟩⟩)
    · rcases small x k hx E with rfl | rfl
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨0, .inl ⟨rfl, rfl⟩⟩)
    · rcases descent x.toNat y x k hy h (Int.self_le_toNat x) (by linear_combination E) with
        ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
      · exact .inr (.inl ⟨m + 1, by omega, .inr ⟨h2, h1⟩⟩)
      · exact .inr (.inr ⟨m + 1, .inr ⟨h2, h1⟩⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨n, hn, h⟩ | ⟨n, h⟩)
    · norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨6, by linear_combination A101265_inv m⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨5, by linear_combination A032908_inv n⟩
