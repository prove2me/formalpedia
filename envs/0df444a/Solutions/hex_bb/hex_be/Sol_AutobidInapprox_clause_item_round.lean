-- Prove2me | solution 1 for AutobidInapprox.clause_item_round
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:19:43.570544+00:00
-- url     : https://prove2.me/submissions/9494f152-8b45-40a0-aa08-5c544ff57c93

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (j : S) (C : N)
    (A : Finset N) (ε : ℝ) (hε : 0 < ε) (hM : 1 ≤ I.M) (hC : I.val C j = 1 + ε) (hCA : C ∉ A)
    (hA : ∀ a ∈ A, I.val a j = 1 / I.M) (h0 : ∀ i, i ≠ C → i ∉ A → I.val i j = 0)
    (m : N → ℝ) (hm : ∀ i, 1 ≤ m i ∧ m i ≤ I.M) (x : N → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (htop : ∀ i, 0 < x i → I.IsTopBid m i j) (hsum : ∑ i, x i = 1) :
    x C = 1 ∧ (∀ i, i ≠ C → x i = 0) ∧ ∑ i, x i * I.highestOther m i j ≤ 1 ∧
      ((∀ a ∈ A, m a < 2) → ∑ i, x i * I.highestOther m i j ≤ 2 / I.M) := by
  have hM0 : 0 < I.M := by linarith
  -- bids of other bidders
  have hbid : ∀ i, i ≠ C → I.bid m i j ≤ m i / I.M ∧ I.bid m i j ≤ 1 ∧ 0 ≤ I.bid m i j := by
    intro i hi
    unfold Instance.bid
    by_cases ha : i ∈ A
    · rw [hA i ha]
      have h1 := hm i
      refine ⟨by rw [mul_one_div], ?_, mul_nonneg (by linarith [h1.1]) (by positivity)⟩
      rw [mul_one_div, div_le_one hM0]; exact h1.2
    · rw [h0 i hi ha, mul_zero]
      exact ⟨div_nonneg (by linarith [(hm i).1]) hM0.le, by norm_num, le_rfl⟩
  have hbC : 1 < I.bid m C j := by
    unfold Instance.bid; rw [hC]; nlinarith [(hm C).1]
  have hz : ∀ i, i ≠ C → x i = 0 := by
    intro i hi
    rcases (hx0 i).lt_or_eq with h | h
    · have := htop i h C
      linarith [(hbid i hi).2.1]
    · exact h.symm
  have hxC : x C = 1 := by
    rw [Finset.sum_eq_single C (fun b _ hb => hz b hb) (by simp)] at hsum; exact hsum
  have hrev : ∑ i, x i * I.highestOther m i j = I.highestOther m C j := by
    rw [Finset.sum_eq_single C (fun b _ hb => by rw [hz b hb, zero_mul]) (by simp), hxC, one_mul]
  have hHO : ∀ c : ℝ, 0 ≤ c → (∀ i, i ≠ C → I.bid m i j ≤ c) → I.highestOther m C j ≤ c :=
    fun c hc h => (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩
  refine ⟨hxC, hz, ?_, fun h2 => ?_⟩
  · rw [hrev]; exact hHO 1 (by norm_num) (fun i hi => (hbid i hi).2.1)
  · rw [hrev]
    refine hHO _ (by positivity) (fun i hi => ?_)
    by_cases ha : i ∈ A
    · have := (hbid i hi).1
      have h3 : m i / I.M ≤ 2 / I.M := div_le_div_of_nonneg_right (h2 i ha).le hM0.le
      linarith
    · unfold Instance.bid; rw [h0 i hi ha, mul_zero]; positivity
