-- Prove2me | solution 1 for EmulationTimeReadout.event_gap_deficit
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:44:23.986058+00:00
-- url     : https://prove2.me/submissions/351316bd-c825-4cf8-9f5f-7fa233f92d83

import Mathlib

open scoped BigOperators

theorem solution (n : Nat) (d : Fin n → ℝ)
    (hzero : (∑ i, d i) = 0) (event : Finset (Fin n)) :
    let pos := fun i => max (d i) 0
    let neg := fun i => max (-d i) 0
    let outside := Finset.univ \ event
    (∑ i, |d i|) / 2 - |∑ i ∈ event, d i| =
      min ((∑ i ∈ outside, pos i) + ∑ i ∈ event, neg i)
          ((∑ i ∈ outside, neg i) + ∑ i ∈ event, pos i) := by
  intro pos neg outside
  have hd : ∀ i, d i = pos i - neg i := fun i => by
    simp only [pos, neg]; rcases le_total (d i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have ha : ∀ i, |d i| = pos i + neg i := fun i => by
    simp only [pos, neg]; rcases le_total (d i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  have split : ∀ f : Fin n → ℝ, ∑ i, f i = ∑ i ∈ outside, f i + ∑ i ∈ event, f i := fun f =>
    (Finset.sum_sdiff (Finset.subset_univ event)).symm
  have h1 := split pos
  have h2 := split neg
  have hS : ∑ i, |d i| = ∑ i, pos i + ∑ i, neg i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => ha i
  have hZ : ∑ i, d i = ∑ i, pos i - ∑ i, neg i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hd i
  have hE : ∑ i ∈ event, d i = ∑ i ∈ event, pos i - ∑ i ∈ event, neg i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hd i
  rw [hS, hE]
  rcases le_total (∑ i ∈ event, pos i - ∑ i ∈ event, neg i) 0 with h | h
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]; linarith
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]; linarith
