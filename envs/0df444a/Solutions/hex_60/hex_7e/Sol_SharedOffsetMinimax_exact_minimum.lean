-- Prove2me | solution 1 for SharedOffsetMinimax.exact_minimum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T11:45:18.723371+00:00
-- url     : https://prove2.me/submissions/1d699b01-b0d9-46a0-b7ad-c7f8831d8f18

import Definitions.hex_64.hex_7b.Def_T69S02SharedOffset
import Mathlib.Tactic.Linarith

noncomputable section
open SharedOffsetMinimax

private theorem left_le_max {n : ℕ} (left : Index n → ℝ) (i : Index n) :
    left i ≤ maxLeft left := by
  exact Finset.le_sup' left (Finset.mem_univ i)

private theorem min_right_bound {n : ℕ} (right : Index n → ℝ) (i : Index n) :
    minRight right ≤ right i := by
  exact Finset.inf'_le right (Finset.mem_univ i)

private theorem max_le_of_all {n : ℕ} (left : Index n → ℝ) (x : ℝ)
    (h : ∀ i, left i ≤ x) : maxLeft left ≤ x := by
  exact Finset.sup'_le _ _ (fun i _ => h i)

private theorem le_min_of_all {n : ℕ} (right : Index n → ℝ) (x : ℝ)
    (h : ∀ i, x ≤ right i) : x ≤ minRight right := by
  exact Finset.le_inf' _ _ (fun i _ => h i)

private theorem loss_lower {n : ℕ} (left right : Index n → ℝ) (b : ℝ) :
    max 0 ((maxLeft left - minRight right) / 2) ≤ maximumLoss left right b := by
  have hnonneg : 0 ≤ maximumLoss left right b := by
    have hi := Finset.le_sup' (fun i : Index n => intervalLoss left right i b)
      (Finset.mem_univ (0 : Index n))
    exact le_trans (le_max_left 0 _) hi
  have hL : maxLeft left ≤ b + maximumLoss left right b := by
    apply max_le_of_all
    intro i
    have hi : intervalLoss left right i b ≤ maximumLoss left right b :=
      Finset.le_sup' (fun j : Index n => intervalLoss left right j b) (Finset.mem_univ i)
    have hli : left i - b ≤ intervalLoss left right i b :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hR : b - maximumLoss left right b ≤ minRight right := by
    apply le_min_of_all
    intro i
    have hi : intervalLoss left right i b ≤ maximumLoss left right b :=
      Finset.le_sup' (fun j : Index n => intervalLoss left right j b) (Finset.mem_univ i)
    have hri : b - right i ≤ intervalLoss left right i b :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  apply max_le hnonneg
  linarith

private theorem midpoint_loss_upper {n : ℕ} (left right : Index n → ℝ) :
    maximumLoss left right (midpoint left right) ≤
      max 0 ((maxLeft left - minRight right) / 2) := by
  apply Finset.sup'_le
  intro i hi
  have hl := left_le_max left i
  have hr := min_right_bound right i
  have hbase : (maxLeft left - minRight right) / 2 ≤
      max 0 ((maxLeft left - minRight right) / 2) := le_max_right _ _
  have hz : (0 : ℝ) ≤ max 0 ((maxLeft left - minRight right) / 2) := le_max_left _ _
  unfold intervalLoss midpoint
  apply max_le hz
  apply max_le <;> linarith

theorem solution {n : ℕ} (lo hi : ℝ) (left right : Index n → ℝ)
    (h : ValidIntervals lo hi left right) :
    ((∃ b : ℝ, lo ≤ b ∧ b ≤ hi ∧ AllIndividuallyOptimal left right b) ↔
      maxLeft left ≤ minRight right) ∧
    (lo ≤ midpoint left right ∧ midpoint left right ≤ hi ∧
      maximumLoss left right (midpoint left right) =
        max 0 ((maxLeft left - minRight right) / 2) ∧
      ∀ b : ℝ, lo ≤ b → b ≤ hi →
        maximumLoss left right (midpoint left right) ≤ maximumLoss left right b) := by
  have hloL : lo ≤ maxLeft left := le_trans (h 0).1 (left_le_max left 0)
  have hLhi : maxLeft left ≤ hi := by
    apply max_le_of_all
    intro i
    exact le_trans (h i).2.1 (h i).2.2
  have hloR : lo ≤ minRight right := by
    apply le_min_of_all
    intro i
    exact le_trans (h i).1 (h i).2.1
  have hRhi : minRight right ≤ hi := le_trans (min_right_bound right 0) (h 0).2.2
  constructor
  · constructor
    · rintro ⟨b, _, _, hb⟩
      have hLb : maxLeft left ≤ b := max_le_of_all left b (fun i => (hb i).1)
      have hbR : b ≤ minRight right := le_min_of_all right b (fun i => (hb i).2)
      exact le_trans hLb hbR
    · intro hLR
      refine ⟨maxLeft left, hloL, hLhi, ?_⟩
      intro i
      exact ⟨left_le_max left i, le_trans hLR (min_right_bound right i)⟩
  · have hloMid : lo ≤ midpoint left right := by
      unfold midpoint
      linarith
    have hMidHi : midpoint left right ≤ hi := by
      unfold midpoint
      linarith
    have hExact : maximumLoss left right (midpoint left right) =
        max 0 ((maxLeft left - minRight right) / 2) :=
      le_antisymm (midpoint_loss_upper left right) (loss_lower left right (midpoint left right))
    refine ⟨hloMid, hMidHi, hExact, ?_⟩
    intro b _ _
    rw [hExact]
    exact loss_lower left right b

#print axioms solution
