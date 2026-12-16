-- Prove2me | solution 1 for Sublemma.MO.mo_321862
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:52:52.980861+00:00
-- url     : https://prove2.me/submissions/3285120a-5df4-416a-b111-9af1ef8eb40f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

theorem prime_of_321862 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 1681)
    (h : ∀ m ∈ Finset.Icc 2 40, m * m ≤ p → ¬ m ∣ p) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm40 : m ≤ 40 := by
    by_contra hc
    have h41 : 41 ≤ m := by omega
    have hsq : 41 * 41 ≤ m * m := Nat.mul_le_mul h41 h41
    omega
  exact h m (Finset.mem_Icc.2 ⟨hm2, hm40⟩) hmm

theorem aux1_321862 : ∀ n ∈ Finset.Icc 1 40, 2 ≤ n ^ 2 - n + 41 ∧ n ^ 2 - n + 41 < 1681 ∧
    ∀ m ∈ Finset.Icc 2 40, m * m ≤ n ^ 2 - n + 41 → ¬ m ∣ n ^ 2 - n + 41 := by
  decide +kernel

theorem aux2_321862 : ∀ a ∈ Finset.Icc 1 40, ∀ b ∈ Finset.Icc 1 40,
    a ^ 2 - a + 41 = b ^ 2 - b + 41 → a = b := by
  decide +kernel

theorem solution : (∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41)) ∧
    Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by
  constructor
  · intro n hn
    obtain ⟨h2, hlt, h⟩ := aux1_321862 n hn
    exact prime_of_321862 _ h2 hlt h
  · intro a ha b hb h
    have ha2 : a ∈ Finset.Icc 1 40 := by simpa using ha
    have hb2 : b ∈ Finset.Icc 1 40 := by simpa using hb
    exact aux2_321862 a ha2 b hb2 h
