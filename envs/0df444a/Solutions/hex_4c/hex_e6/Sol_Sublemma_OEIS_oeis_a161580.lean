-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a161580
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:18.721908+00:00
-- url     : https://prove2.me/submissions/10b5321e-f1ab-4749-9a13-5ae3b9578f11

import Mathlib
import Definitions.hex_66.hex_30.Def_Sublemma_Rem_oeis_a161580

set_option autoImplicit false

open Problem

-- Argument of the merged proof by @agchua: for odd k let W(j) = t(j) for odd j and t(j+k-1) for
-- even j; W(j+1) + W(j) + t(j) + t(j+k) is even, W(j) + t(j) is even at solutions, so W flips
-- exactly at solutions.

namespace M03A161580

open Problem

def W (k j : ℕ) : ℕ := if j % 2 = 1 then A010060 j else A010060 (j + k - 1)

theorem pair (i : ℕ) : A010060 (2 * i) + A010060 (2 * i + 1) = 1 := by
  rcases i.eq_zero_or_pos with rfl | hi
  · norm_num [A010060]
  unfold A010060
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * i), Nat.digits_def' (by norm_num) (by omega : 0 < 2 * i + 1)]
  simp only [List.sum_cons, Nat.mul_mod_right, Nat.mul_add_mod, show (2 * i + 1) / 2 = i by omega, Nat.mul_div_cancel_left i two_pos]
  omega

theorem fact (k j : ℕ) (hk : k % 2 = 1) :
    (W k (j + 1) + W k j + A010060 j + A010060 (j + k)) % 2 = 0 ∧
    (A010060 j + A010060 (j + k) = 1 → (W k j + A010060 j) % 2 = 0) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · have := pair i
    have := pair (i + r)
    simp (disch := omega) only [W, if_pos, if_neg, show 2 * i + (2 * r + 1) - 1 = 2 * (i + r) by omega,
      show 2 * (i + r) + 1 = 2 * i + (2 * r + 1) by ring] at *
    omega
  · simp (disch := omega) only [W, if_pos, if_neg,
      show 2 * i + 1 + 1 + (2 * r + 1) - 1 = 2 * i + 1 + (2 * r + 1) by omega]
    omega

end M03A161580

open Problem M03A161580 in
theorem solution : ∀ k : ℕ, k % 2 = 1 → ∀ n m : ℕ, n < m →
    A010060 n + A010060 (n + k) = 1 → A010060 m + A010060 (m + k) = 1 →
    (∀ j : ℕ, n < j → j < m → A010060 j + A010060 (j + k) ≠ 1) →
    A010060 m ≠ A010060 n := by
  intro k hk n m hnm hn hm hgap
  have t (j : ℕ) : A010060 j < 2 := Nat.mod_lt _ two_pos
  have hc : ∀ j, n + 1 ≤ j → j ≤ m → (W k j + W k n + 1) % 2 = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => have := (fact k n hk).1; omega
    | succ j hj ih =>
      intro hjm
      have := (fact k j hk).1
      have := hgap j (by omega) (by omega)
      have := t j
      have := t (j + k)
      have := ih (by omega)
      omega
  have := hc m hnm le_rfl
  have := (fact k m hk).2 hm
  have := (fact k n hk).2 hn
  have := t m
  have := t n
  omega
