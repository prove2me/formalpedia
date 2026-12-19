-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_equilibrium_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:33:17.864809+00:00
-- url     : https://prove2.me/submissions/7993762d-1b30-4b06-ab6f-110ea2da8a35

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical
open AutobidInapprox

namespace CGS

variable (k : ℕ) (ε M : ℝ)

lemma one_ne : (1 : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]

lemma vC0 : (clauseGadget k ε M).val 0 0 = 1 + ε := by simp [clauseGadget]
lemma vC1 : (clauseGadget k ε M).val 0 1 = (1 + ε) / M := by simp [clauseGadget]
lemma vI0 : (clauseGadget k ε M).val 1 0 = 0 := by simp [clauseGadget, one_ne k]
lemma vI1 : (clauseGadget k ε M).val 1 1 = 1 := by simp [clauseGadget, one_ne k]
lemma vL0 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 0 = 1 / M := by simp [clauseGadget, h0, h1]
lemma vL1 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 1 = 0 := by simp [clauseGadget, h0, h1]

lemma ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ B) :
    I.highestOther m i j ≤ B := by
  unfold Instance.highestOther
  refine (Finset.fold_max_le B).2 ⟨hB, fun k hk => h k ?_⟩
  simp at hk; exact hk

lemma bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

lemma ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

end CGS

theorem solution (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ)
    (heq : (clauseGadget k ε M).IsEquilibrium m x) :
    x 0 0 = 1 ∧ (1 + ε - (clauseGadget k ε M).price m 0 0 ≤ x 0 1 ∨ x 0 1 = 1) := by
  set I := clauseGadget k ε M with hI
  obtain ⟨hmb, hxb, htop, hfull, hros, hpace⟩ := heq
  have hIM : I.M = M := rfl
  have hM0 : 0 < M := by linarith
  have hres : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, hI, clauseGadget]
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := by
    intro i j; simp only [Instance.price, hres]; exact max_eq_right (CGS.ho_nonneg _ _ _ _)
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hm1 : ∀ i, 1 ≤ m i := fun i => (hmb i).1
  have hmM : ∀ i, m i ≤ M := fun i => (hmb i).2
  -- every item is fully allocated (there is always a top bidder and no reserve)
  have hsum : ∀ j, ∑ i, x i j = 1 := by
    intro j
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
      Finset.univ_nonempty
    rcases (hfull j).1.lt_or_eq with h | h
    · have := ((hfull j).2 h i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [hres] at this; exact absurd this (lt_irrefl 0)
    · exact h
  -- item 0: only `C` can win
  have bC0 : 1 + ε ≤ I.bid m 0 0 := by
    rw [bid, CGS.vC0]; nlinarith [hm1 0]
  have bO0 : ∀ i, i ≠ 0 → I.bid m i 0 ≤ 1 := by
    intro i h0
    rw [bid]
    by_cases h1 : i = 1
    · subst h1; rw [CGS.vI0]; simp
    rw [CGS.vL0 k ε M i h0 h1, mul_one_div, div_le_one hM0]; exact hmM i
  have hx00 : ∀ i, i ≠ 0 → x i 0 = 0 := by
    intro i h0
    rcases (hxb i 0).1.lt_or_eq with h | h
    · have := (htop i 0 h).1 0
      have := bO0 i h0
      linarith
    · exact h.symm
  have hxC0 : x 0 0 = 1 := by
    rw [← hsum 0, Finset.sum_eq_single 0 (fun b _ hb => hx00 b hb) (by simp)]
  refine ⟨hxC0, ?_⟩
  -- item 1: labels bid 0 and cannot win
  have bC1pos : 0 < I.bid m 0 1 := by
    rw [bid, CGS.vC1]; have := hm1 0; positivity
  have hxL1 : ∀ i, i ≠ 0 → i ≠ 1 → x i 1 = 0 := by
    intro i h0 h1
    rcases (hxb i 1).1.lt_or_eq with h | h
    · have := (htop i 1 h).1 0
      rw [bid i, CGS.vL1 k ε M i h0 h1, mul_zero] at this
      linarith
    · exact h.symm
  have hsum1 : x 0 1 + x 1 1 = 1 := by
    rw [← hsum 1, Finset.sum_eq_add 0 1 (CGS.one_ne k).symm
      (fun c _ hc => hxL1 c hc.1 hc.2) (by simp) (by simp)]
  rcases (hxb 0 1).2.lt_or_eq with hy | hy
  · left
    have hx11 : 0 < x 1 1 := by linarith
    -- incumbent's RoS bounds `C`'s bid on the incumbent item by `1`
    have hpI : I.bid m 0 1 ≤ I.price m 1 1 := by
      rw [hprice]; exact CGS.bid_le_ho I m (CGS.one_ne k).symm 1
    have hrosI := hros 1
    simp only [Fin.sum_univ_two] at hrosI
    rw [hx00 1 (CGS.one_ne k), CGS.vI0, CGS.vI1] at hrosI
    have hbC1 : I.bid m 0 1 ≤ 1 := by
      have : x 1 1 * I.price m 1 1 ≤ x 1 1 * 1 := by linarith
      have := le_of_mul_le_mul_left this hx11
      linarith
    have hmC : m 0 ≠ I.M := by
      intro h
      rw [bid, h, hIM, CGS.vC1] at hbC1
      have : M * ((1 + ε) / M) = 1 + ε := by field_simp
      linarith
    have hpC := hpace 0 hmC
    simp only [Fin.sum_univ_two] at hpC
    rw [hxC0, CGS.vC0, CGS.vC1] at hpC
    have hy0 : 0 ≤ x 0 1 := (hxb 0 1).1
    have hpC1 : x 0 1 * I.price m 0 1 ≤ x 0 1 := by
      rcases hy0.lt_or_eq with hpos | hzero
      · have hle : I.price m 0 1 ≤ I.bid m 0 1 := by
          rw [hprice]
          exact CGS.ho_le I m 0 1 _ bC1pos.le (fun i' _ => (htop 0 1 hpos).1 i')
        nlinarith
      · rw [← hzero]; simp
    have : 0 ≤ x 0 1 * ((1 + ε) / M) := by positivity
    linarith
  · right; exact hy
