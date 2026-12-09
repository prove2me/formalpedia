-- Prove2me | solution 1 for MindUpload.CounterWrap.exactTotalsFromWrappedIntervals
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T01:33:04.516275+00:00
-- url     : https://prove2.me/submissions/e5f250c6-6e36-41a2-835d-e30e7e774cc7

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

/-- Greedy distribution of `k` units over the capacities `a i` on a finset:
any `k` below the total capacity is attained exactly. -/
lemma counterWrap_exists_q_of_le_sum {n : ℕ} (a : Fin n → ℕ) :
    ∀ (s : Finset (Fin n)) (k : ℕ), k ≤ ∑ i ∈ s, a i →
    ∃ q : Fin n → ℕ, (∀ i, q i ≤ a i) ∧ ∑ i ∈ s, q i = k := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro k hk
    simp at hk
    subst hk
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | insert i s hi ih =>
    intro k hk
    rw [Finset.sum_insert hi] at hk
    set qi := min k (a i) with hqi_def
    have hqi_le : qi ≤ a i := min_le_right _ _
    have hqi_le_k : qi ≤ k := min_le_left _ _
    have hrest : k - qi ≤ ∑ j ∈ s, a j := by
      by_cases h : k ≤ a i
      · have hqi : qi = k := min_eq_left h
        rw [hqi, Nat.sub_self]
        exact Nat.zero_le _
      · have hai : a i ≤ k := le_of_not_ge h
        have hqi : qi = a i := min_eq_right hai
        rw [hqi]
        omega
    obtain ⟨q', hq'le, hq'sum⟩ := ih (k - qi) hrest
    refine ⟨Function.update q' i qi, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hqi_le
      · have hupd : Function.update q' i qi j = q' j := by
          simp [hj]
        rw [hupd]
        exact hq'le j
    · rw [Finset.sum_insert hi, Function.update_self]
      have hsum_eq : ∑ j ∈ s, Function.update q' i qi j = ∑ j ∈ s, q' j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
      rw [hsum_eq, hq'sum]
      omega

theorem solution {n : ℕ} (M T : ℕ) (r C : Fin n → ℕ)
    (hM : 0 < M) (hr : ∀ i, r i < M) (hC : ∀ i, r i ≤ C i) :
    (∃ d : Fin n → ℕ, (∀ i, d i % M = r i ∧ d i ≤ C i) ∧ (∑ i, d i) = T) ↔
    ∃ k : ℕ, k ≤ (∑ i, (C i - r i) / M) ∧ T = (∑ i, r i) + M * k := by
  constructor
  · rintro ⟨d, hd, hsum⟩
    have hd_eq : ∀ i, d i = r i + M * (d i / M) := by
      intro i
      have h := Nat.mod_add_div (d i) M
      rw [(hd i).1] at h
      omega
    refine ⟨∑ i, d i / M, ?_, ?_⟩
    · apply Finset.sum_le_sum
      intro i _
      rw [Nat.le_div_iff_mul_le hM]
      have h := Nat.mod_add_div (d i) M
      rw [(hd i).1] at h
      have hcomm : (d i / M) * M = M * (d i / M) := Nat.mul_comm _ _
      have hdle := (hd i).2
      have hri := hC i
      omega
    · rw [← hsum]
      calc ∑ i, d i = ∑ i, (r i + M * (d i / M)) :=
            Finset.sum_congr rfl (fun i _ => hd_eq i)
        _ = (∑ i, r i) + ∑ i, M * (d i / M) := Finset.sum_add_distrib
        _ = (∑ i, r i) + M * (∑ i, d i / M) := by rw [Finset.mul_sum]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨q, hqle, hqsum⟩ :=
      counterWrap_exists_q_of_le_sum (fun i => (C i - r i) / M) Finset.univ k hk
    refine ⟨fun i => r i + M * q i, ?_, ?_⟩
    · intro i
      constructor
      · show (r i + M * q i) % M = r i
        rw [Nat.add_comm (r i) (M * q i), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (hr i)]
      · show r i + M * q i ≤ C i
        have h1 : M * ((C i - r i) / M) ≤ C i - r i := by
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self _ _
        have h2 : r i + M * q i ≤ r i + M * ((C i - r i) / M) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left M (hqle i)) _
        have h3 : r i + (C i - r i) = C i := Nat.add_sub_cancel' (hC i)
        omega
    · calc ∑ i, (r i + M * q i) = (∑ i, r i) + ∑ i, M * q i :=
            Finset.sum_add_distrib
        _ = (∑ i, r i) + M * (∑ i, q i) := by rw [Finset.mul_sum]
        _ = (∑ i, r i) + M * k := by rw [hqsum]
