-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a286387
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:23.087471+00:00
-- url     : https://prove2.me/submissions/12474ac9-b96e-4454-a5ee-c5df5bb185b4

import Mathlib
import Definitions.hex_c6.hex_f8.Def_Sublemma_Rem_oeis_a286387

set_option autoImplicit false

open Problem

/-!
# A286387: `stern (n^2)` depends only on the odd part of `n`

`stern (2 m) = stern m`, so `stern (2^k x) = stern x`. For `i = 2^e o` with `o` odd,
`i^2 = 2^(2e) o^2`, hence `a i = stern (o^2)`, while `A103391 (1 + i) = (o + 3) / 2`, which
determines the odd number `o`. For `i = 0` the same holds with `o = 0` (`A103391 1 = 1`), and
`(o + 3) / 2` is injective on `o ∈ {0} ∪ odd`, so equal values of `A103391 (1 + ·)` give
equal values of `a`.
-/

open Problem

theorem OMA.stern_two_mul286387 (m : ℕ) : stern (2 * m) = stern m := by
  rcases m with _ | k
  · rfl
  · rw [show 2 * (k + 1) = 2 * k + 2 by ring, stern, if_pos (by omega),
      show (2 * k + 2) / 2 = k + 1 by omega]

theorem OMA.stern_two_pow286387 (e x : ℕ) : stern (2 ^ e * x) = stern x := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, OMA.stern_two_mul286387, ih]

/-- For `i = 2^e o` with `o` odd: `a i = stern (o^2)` and `A103391 (1 + i) = (o + 3) / 2`;
for `i = 0` the same with `o = 0`. -/
theorem OMA.odd_part286387 (i : ℕ) :
    ∃ o : ℕ, (o = 0 ∨ o % 2 = 1) ∧ a i = stern (o ^ 2) ∧ A103391 (1 + i) = (o + 3) / 2 := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨0, .inl rfl, rfl, by simp [A103391]⟩
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hi
  have ho := Nat.odd_iff.mp ho
  refine ⟨o, .inr ho, ?_, ?_⟩
  · rw [a, show (2 ^ e * o) ^ 2 = 2 ^ (2 * e) * o ^ 2 by ring, OMA.stern_two_pow286387]
  · rw [A103391, if_neg (by omega), Nat.add_sub_cancel_left,
      padicValNat_base_pow_mul (by norm_num) (by omega),
      padicValNat.eq_zero_of_not_dvd (by omega), zero_add, Nat.mul_div_cancel_left o (by positivity)]

theorem solution : ∀ i j : ℕ, A103391 (1 + i) = A103391 (1 + j) → a i = a j := by
  intro i j h
  obtain ⟨o, ho, h1, h2⟩ := OMA.odd_part286387 i
  obtain ⟨o', ho', h1', h2'⟩ := OMA.odd_part286387 j
  rw [h2, h2'] at h
  rw [h1, h1', show o = o' by omega]
