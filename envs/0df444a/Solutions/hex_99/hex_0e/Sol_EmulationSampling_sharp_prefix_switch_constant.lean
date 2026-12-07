-- Prove2me | solution 1 for EmulationSampling.sharp_prefix_switch_constant
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T09:22:38.299756+00:00
-- url     : https://prove2.me/submissions/8f3b0ea2-fd3e-43a9-a89a-20b9011bfda3

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

open scoped BigOperators

/-- The 0/1 weight attached to a Boolean mask. -/
def v22T (k : ℕ) (takeBin : Fin (k+1) → Bool) (i : ℕ) : ℝ :=
  if h : i < k+1 then (if takeBin ⟨i,h⟩ = true then 1 else 0) else 0

lemma v22T_zero_or_one (k : ℕ) (takeBin : Fin (k+1) → Bool) :
    ∀ i, v22T k takeBin i = 0 ∨ v22T k takeBin i = 1 := by
  intro i
  unfold v22T
  split_ifs with h hb
  · right; rfl
  · left; rfl
  · left; rfl

/-- Summation by parts, rewritten so that the boundary term at the total sum is zero. -/
lemma v22_abel_range (k : ℕ) (f g : ℕ → ℝ)
    (h : ∑ i ∈ Finset.range (k+1), g i = 0) :
    ∑ i ∈ Finset.range (k+1), f i * g i
      = ∑ i ∈ Finset.range k, (f i - f (i+1)) * (∑ m ∈ Finset.range (i+1), g m) := by
  have hb := Finset.sum_range_by_parts f g (k+1)
  simp only [smul_eq_mul] at hb
  rw [h, mul_zero, zero_sub] at hb
  rw [hb]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Upper bound: the functional is controlled by the total switch mass. -/
lemma v22_range_le (k : ℕ) (T R : ℕ → ℝ)
    (hsum : ∑ i ∈ Finset.range (k+1), R i = 0)
    (hpref : ∀ j ∈ Finset.range k, |∑ i ∈ Finset.range (j+1), R i| ≤ 1) :
    |∑ i ∈ Finset.range (k+1), T i * R i|
      ≤ ∑ i ∈ Finset.range k, |T i - T (i+1)| := by
  rw [v22_abel_range k T R hsum]
  calc
    |∑ i ∈ Finset.range k, (T i - T (i+1)) * (∑ m ∈ Finset.range (i+1), R m)|
        ≤ ∑ i ∈ Finset.range k, |(T i - T (i+1)) * (∑ m ∈ Finset.range (i+1), R m)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range k, |T i - T (i+1)| * |∑ m ∈ Finset.range (i+1), R m| := by
          simp [abs_mul]
    _ ≤ ∑ i ∈ Finset.range k, |T i - T (i+1)| * 1 := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hpref i hi) (abs_nonneg _)
    _ = ∑ i ∈ Finset.range k, |T i - T (i+1)| := by simp

/-- Sharpness: a 0/1 weight has a residual attaining the switch mass. -/
lemma v22_range_ge (k : ℕ) (T : ℕ → ℝ) (hT : ∀ i, T i = 0 ∨ T i = 1) (C : ℝ)
    (h : ∀ R : ℕ → ℝ, (∑ i ∈ Finset.range (k+1), R i) = 0 →
      (∀ j ∈ Finset.range k, |∑ i ∈ Finset.range (j+1), R i| ≤ 1) →
      |∑ i ∈ Finset.range (k+1), T i * R i| ≤ C) :
    ∑ i ∈ Finset.range k, |T i - T (i+1)| ≤ C := by
  let P : ℕ → ℝ := fun m => if m = 0 then 0 else if m - 1 < k then T (m-1) - T (m-1+1) else 0
  let R : ℕ → ℝ := fun i => P (i+1) - P i
  have hP0 : P 0 = 0 := by simp [P]
  have hPsucc : ∀ j < k, P (j+1) = T j - T (j+1) := by
    intro j hj
    simp [P, hj]
  have hPk1 : P (k+1) = 0 := by
    simp [P]
  have hsumR : ∑ i ∈ Finset.range (k+1), R i = 0 := by
    have hs := Finset.sum_range_sub P (k+1)
    simp only [R]
    rw [hs, hPk1, hP0]
    ring
  have hprefR : ∀ j ∈ Finset.range k, |∑ i ∈ Finset.range (j+1), R i| ≤ 1 := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hs := Finset.sum_range_sub P (j+1)
    simp only [R]
    rw [hs, hP0, sub_zero, hPsucc j hjk]
    rcases hT j with h1 | h1 <;> rcases hT (j+1) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hval := h R hsumR hprefR
  have hsel : ∑ i ∈ Finset.range (k+1), T i * R i = ∑ i ∈ Finset.range k, |T i - T (i+1)| := by
    rw [v22_abel_range k T R hsumR]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hPj : ∑ m ∈ Finset.range (j+1), R m = T j - T (j+1) := by
      have hs := Finset.sum_range_sub P (j+1)
      simp only [R]
      rw [hs, hP0, sub_zero, hPsucc j hjk]
    rw [hPj]
    rcases hT j with h1 | h1 <;> rcases hT (j+1) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  rw [hsel] at hval
  rwa [abs_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _))] at hval

lemma v22_total_conv (k : ℕ) (r : Fin (k+1) → ℝ) :
    (∑ i : Fin (k+1), r i)
      = ∑ i ∈ Finset.range (k+1), (if h : i < k+1 then r ⟨i,h⟩ else 0) :=
  Finset.sum_fin_eq_sum_range r

lemma v22_prefix_conv (k : ℕ) (r : Fin (k+1) → ℝ) (j : Fin k) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (k+1) => i ≤ j.castSucc), r i)
      = ∑ i ∈ Finset.range (j.val + 1), (if h : i < k+1 then r ⟨i,h⟩ else 0) := by
  rw [Finset.sum_filter]
  rw [Finset.sum_fin_eq_sum_range (fun i : Fin (k+1) => if i ≤ j.castSucc then r i else 0)]
  have hsub : Finset.range (j.val + 1) ⊆ Finset.range (k+1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    have := j.isLt
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : i < k+1 := by omega
    rw [dif_pos hi', dif_pos hi']
    have hle : (⟨i, hi'⟩ : Fin (k+1)) ≤ j.castSucc := by
      rw [Fin.le_def]
      simpa using Nat.le_of_lt_succ hi
    rw [if_pos hle]
  · intro x hx hxnot
    rw [Finset.mem_range] at hx hxnot
    rw [dif_pos hx]
    have hle : ¬ ((⟨x, hx⟩ : Fin (k+1)) ≤ j.castSucc) := by
      rw [Fin.le_def]
      simp only [Fin.val_castSucc]
      omega
    rw [if_neg hle]

lemma v22_selected_conv (k : ℕ) (takeBin : Fin (k+1) → Bool) (r : Fin (k+1) → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (k+1) => takeBin i = true), r i)
      = ∑ i ∈ Finset.range (k+1), v22T k takeBin i * (if h : i < k+1 then r ⟨i,h⟩ else 0) := by
  rw [Finset.sum_filter]
  rw [Finset.sum_fin_eq_sum_range (fun i : Fin (k+1) => if takeBin i = true then r i else 0)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have key : (if h : i < k+1 then (if takeBin ⟨i, h⟩ = true then r ⟨i, h⟩ else 0) else 0)
      = v22T k takeBin i * (if h : i < k+1 then r ⟨i,h⟩ else 0) := by
    unfold v22T
    simp only [dif_pos hi]
    by_cases hb : takeBin ⟨i, hi⟩ = true <;> simp [hb]
  exact key

lemma v22_switch_eq (k : ℕ) (takeBin : Fin (k+1) → Bool) :
    (∑ i ∈ Finset.range k, |v22T k takeBin i - v22T k takeBin (i+1)|)
      = ((Finset.univ.filter (fun j : Fin k => takeBin j.castSucc ≠ takeBin j.succ)).card : ℝ) := by
  have hcard : ((Finset.univ.filter (fun j : Fin k => takeBin j.castSucc ≠ takeBin j.succ)).card : ℝ)
      = ∑ j : Fin k, (if takeBin j.castSucc ≠ takeBin j.succ then (1:ℝ) else 0) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
  rw [hcard]
  rw [Finset.sum_fin_eq_sum_range (fun j : Fin k => if takeBin j.castSucc ≠ takeBin j.succ then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [dif_pos hi]
  have h1 : i < k+1 := Nat.lt_succ_of_lt hi
  have h2 : i+1 < k+1 := Nat.succ_lt_succ hi
  have e1 : (⟨i, h1⟩ : Fin (k+1)) = (⟨i, hi⟩ : Fin k).castSucc := by ext; rfl
  have e2 : (⟨i+1, h2⟩ : Fin (k+1)) = (⟨i, hi⟩ : Fin k).succ := by ext; rfl
  unfold v22T
  rw [dif_pos h1, dif_pos h2, e1, e2]
  generalize takeBin ((⟨i, hi⟩ : Fin k).castSucc) = a
  generalize takeBin ((⟨i, hi⟩ : Fin k).succ) = b
  cases a <;> cases b <;> simp

theorem solution (k : Nat) (takeBin : Fin (k + 1) → Bool) (C : ℝ) :
    let switches := (Finset.univ.filter
      (fun j : Fin k => takeBin j.castSucc ≠ takeBin j.succ)).card
    (∀ residual : Fin (k + 1) → ℝ, (∑ i, residual i) = 0 →
      (∀ j : Fin k, |∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i ≤ j.castSucc),
        residual i| ≤ 1) →
      |∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => takeBin i = true),
        residual i| ≤ C) ↔ (switches : ℝ) ≤ C := by
  dsimp only
  constructor
  · intro hfin
    have hrange : ∀ R : ℕ → ℝ, (∑ i ∈ Finset.range (k+1), R i) = 0 →
        (∀ j ∈ Finset.range k, |∑ i ∈ Finset.range (j+1), R i| ≤ 1) →
        |∑ i ∈ Finset.range (k+1), v22T k takeBin i * R i| ≤ C := by
      intro R hsum hpref
      let r : Fin (k+1) → ℝ := fun i => R i.val
      have htotal : (∑ i : Fin (k+1), r i) = 0 := by
        rw [v22_total_conv]
        have hXY : ∑ i ∈ Finset.range (k+1), (if h : i < k+1 then r ⟨i,h⟩ else 0)
            = ∑ i ∈ Finset.range (k+1), R i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [dif_pos (Finset.mem_range.mp hi)]
        rw [hXY, hsum]
      have hprefFin : ∀ j : Fin k,
          |∑ i ∈ Finset.univ.filter (fun i : Fin (k+1) => i ≤ j.castSucc), r i| ≤ 1 := by
        intro j
        rw [v22_prefix_conv]
        have hXY : ∑ i ∈ Finset.range (j.val+1), (if h : i < k+1 then r ⟨i,h⟩ else 0)
            = ∑ i ∈ Finset.range (j.val+1), R i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [dif_pos (by have := j.isLt; omega)]
        rw [hXY]
        exact hpref j.val (Finset.mem_range.mpr j.isLt)
      have hsel := hfin r htotal hprefFin
      rw [v22_selected_conv] at hsel
      have hXY : ∑ i ∈ Finset.range (k+1), v22T k takeBin i * (if h : i < k+1 then r ⟨i,h⟩ else 0)
          = ∑ i ∈ Finset.range (k+1), v22T k takeBin i * R i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [dif_pos (Finset.mem_range.mp hi)]
      rwa [hXY] at hsel
    have h := v22_range_ge k (v22T k takeBin) (v22T_zero_or_one k takeBin) C hrange
    rwa [v22_switch_eq] at h
  · intro hC residual hsum hpref
    have hsumR : (∑ i ∈ Finset.range (k+1), (if h : i < k+1 then residual ⟨i,h⟩ else 0)) = 0 := by
      rw [← v22_total_conv, hsum]
    have hprefR : ∀ j ∈ Finset.range k,
        |∑ i ∈ Finset.range (j+1), (if h : i < k+1 then residual ⟨i,h⟩ else 0)| ≤ 1 := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      rw [← v22_prefix_conv k residual ⟨j, hjk⟩]
      exact hpref ⟨j, hjk⟩
    have hbound := v22_range_le k (v22T k takeBin)
      (fun i => if h : i < k+1 then residual ⟨i,h⟩ else 0) hsumR hprefR
    rw [v22_switch_eq] at hbound
    rw [← v22_selected_conv k takeBin residual] at hbound
    exact le_trans hbound hC
