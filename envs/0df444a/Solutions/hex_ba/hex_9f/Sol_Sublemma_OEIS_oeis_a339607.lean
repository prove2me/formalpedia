-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a339607
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:02.693454+00:00
-- url     : https://prove2.me/submissions/00f9e83c-b82f-48f8-b0a2-87dd3ce40457

import Mathlib
import Definitions.hex_66.hex_a4.Def_Sublemma_Rem_oeis_a339607

set_option autoImplicit false

open Problem

/-!
The greedy list contains a number of each binary weight k. If weight k
never occurs, the list cannot leave the interval below 2^(2^k - 1):
each current weight w in that interval has at most k binary digits.
Appending ones to the digits of w gives an eligible unused number of
weight k in the same interval, so `a` would inject ℕ into a finite set.
-/

open Problem Nat

def E (L : List ℕ) (m : ℕ) := 0 < m ∧ m ∉ L ∧ digits 2 (wt (L.getLastD 0)) <:+: digits 2 m

theorem nE (L : List ℕ) : E L (next L) := by
  let w := wt (L.getLastD 0)
  have := (Nat.le_mul_of_pos_left (L.sum + 1) (by positivity : 0 < 2 ^ (digits 2 w).length)).trans
    (le_add_left _ w)
  refine Nat.sInf_mem (s := {m | E L m}) ⟨w + 2 ^ (digits 2 w).length * (L.sum + 1), by omega, fun h => ?_, ?_⟩
  · have := List.le_sum_of_mem h; omega
  · rw [← digits_append_digits two_pos]; exact (List.prefix_append _ _).isInfix

theorem nl {L m} (h : E L m) : next L ≤ m := Nat.sInf_le (s := {t | E L t}) h

theorem as n : a (n + 1 + 1) = next (terms n) := by simp [a, terms]

theorem tr n : terms n = (List.range (n + 1)).map (a ∘ succ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, ← ih]; simp [terms, a]

theorem ap n : 0 < a (n + 1) := by
  cases n; · simp [a, terms]
  exact as _ ▸ (nE _).1

theorem ai : Function.Injective (a ∘ succ) := by
  have (i j) (h : i < j) : a (i + 1) ≠ a (j + 1) := by
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [as]; exact fun e => (nE _).2.1 (by rw [← e, tr]; exact List.mem_map.2 ⟨i, by simp; omega, rfl⟩)
  intro i j h; by_contra c
  rcases lt_or_gt_of_ne c with c | c; exacts [this _ _ c h, this _ _ c h.symm]

theorem wl n : wt n ≤ (digits 2 n).length := by
  simpa [wt] using List.sum_le_card_nsmul _ 1 fun d h => le_of_lt_succ (digits_lt_base (by decide) h)

theorem wp {n} (hn : 0 < n) : 0 < wt n :=
  (pos_of_ne_zero (getLast_digit_ne_zero 2 hn.ne')).trans_le (List.le_sum_of_mem (List.getLast_mem _))

theorem tp {k} (hk : 0 < k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

theorem pd {w k} (hw : 0 < w) (hwk : w < 2 ^ k) :
    ∃ m, wt m = k ∧ digits 2 w <:+: digits 2 m ∧ m < 2 ^ (2 ^ k - 1) := by
  let L := digits 2 w ++ List.replicate (k - wt w) 1
  have := (digits_length_le_iff (k := k) (by decide) w).2 hwk
  have := wp hw
  have := wl w
  have hL : digits 2 (ofDigits 2 L) = L := by
    refine digits_ofDigits 2 (by decide) L (fun d h => ?_) fun h => ?_
    · rcases List.mem_append.1 h with h | h
      · exact digits_lt_base (by decide) h
      · rw [List.eq_of_mem_replicate h]; omega
    · by_cases hn : k - wt w = 0
      · simpa [L, hn] using getLast_digit_ne_zero 2 hw.ne'
      · have hr : List.replicate (k - wt w) 1 ≠ [] := by simp [hn]
        simp [L, List.getLast_append_of_right_ne_nil _ _ hr]
  refine ⟨ofDigits 2 L, ?_, by rw [hL]; exact (List.prefix_append _ _).isInfix, (digits_length_le_iff (by decide) _).1 ?_⟩
  · rw [wt, hL]; simp [L]; unfold wt at *; omega
  · rw [hL, List.length_append, List.length_replicate]; have := tp (k := k) (by omega); omega

theorem sw {k} (hk : 0 < k) : ∃ n, wt (a (n + 1)) = k := by
  by_contra! hm
  have := tp hk
  have hb n : a (n + 1) < 2 ^ (2 ^ k - 1) := by
    induction n with
    | zero => exact show 1 < _ from Nat.one_lt_two_pow (by omega)
    | succ n ih =>
      have := (wl _).trans ((digits_length_le_iff (by decide) _).2 ih)
      obtain ⟨m, hw, hi, hl⟩ := pd (wp (ap n)) (by omega : wt (a (n + 1)) < 2 ^ k)
      exact as n ▸ (nl ⟨pos_of_ne_zero (by rintro rfl; simp [wt] at hw; omega), fun h => by simp [tr] at h; obtain ⟨j, -, rfl⟩ := h; exact hm j hw, hi⟩).trans_lt hl
  exact not_injective_infinite_finite (fun n => (⟨_, hb n⟩ : Fin _)) fun i j h =>
    ai (congrArg Fin.val h)

theorem solution :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by
  refine ⟨fun n m hn hm h => ?_, fun k hk => ?_⟩
  · have := @ai (n - 1) (m - 1) (by simpa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm] using h); omega
  obtain ⟨n, hn⟩ := sw hk
  by_cases h : k ∈ terms n
  · simp [tr] at h; obtain ⟨j, -, hj⟩ := h; exact ⟨j + 1, by omega, hj⟩
  refine ⟨n + 1 + 1, by omega, (as n).trans (le_antisymm (nl ⟨hk, h, by rw [← hn]; exact List.infix_refl _⟩) ?_)⟩
  obtain ⟨L, R, h⟩ : digits 2 k <:+: _ := hn ▸ (nE (terms n)).2.2
  have := congrArg (ofDigits 2) h
  simp only [List.append_assoc, ofDigits_append, ofDigits_digits] at this
  have := Nat.le_mul_of_pos_left (k + 2 ^ (digits 2 k).length * ofDigits 2 R)
    (by positivity : 0 < 2 ^ L.length)
  omega
