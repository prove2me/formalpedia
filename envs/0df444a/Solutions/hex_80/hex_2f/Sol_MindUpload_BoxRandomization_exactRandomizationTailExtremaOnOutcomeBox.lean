-- Prove2me | solution 1 for MindUpload.BoxRandomization.exactRandomizationTailExtremaOnOutcomeBox
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T02:55:02.761675+00:00
-- url     : https://prove2.me/submissions/17890c2e-e424-4ef2-8250-b63be239f33f

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.SDiff

open scoped BigOperators

theorem solution
    {I : Type} [DecidableEq I] (T : Finset I)
    (Ω : Finset (Finset I)) (w : Finset I → ℕ) (lo hi : I → ℤ)
    (h : ∀ i, lo i ≤ hi i) :
    let feasible := fun y : I → ℤ => ∀ i, lo i ≤ y i ∧ y i ≤ hi i
    let low : I → ℤ := fun i => if i ∈ T then hi i else lo i
    let high : I → ℤ := fun i => if i ∈ T then lo i else hi i
    let mass : (I → ℤ) → ℕ := fun y =>
      ∑ S ∈ Ω, if (∑ i ∈ T \ S, y i) ≤ (∑ i ∈ S \ T, y i) then w S else 0
    feasible low ∧ feasible high ∧
      ∀ y, feasible y → mass low ≤ mass y ∧ mass y ≤ mass high := by
  intro feasible low high mass
  refine ⟨fun i => ?_, fun i => ?_, fun y hy => ⟨?_, ?_⟩⟩
  · simp only [low]; have := h i; split_ifs <;> constructor <;> omega
  · simp only [high]; have := h i; split_ifs <;> constructor <;> omega
  · simp only [mass]
    apply Finset.sum_le_sum
    intro S _
    have a : (∑ i ∈ T \ S, y i) ≤ (∑ i ∈ T \ S, low i) := by
      apply Finset.sum_le_sum; intro i hi
      have : i ∈ T := (Finset.mem_sdiff.mp hi).1
      simp only [low, if_pos this]; exact (hy i).2
    have b : (∑ i ∈ S \ T, low i) ≤ (∑ i ∈ S \ T, y i) := by
      apply Finset.sum_le_sum; intro i hi
      have : i ∉ T := (Finset.mem_sdiff.mp hi).2
      simp only [low, if_neg this]; exact (hy i).1
    split_ifs with h1 h2 <;> omega
  · simp only [mass]
    apply Finset.sum_le_sum
    intro S _
    have a : (∑ i ∈ T \ S, high i) ≤ (∑ i ∈ T \ S, y i) := by
      apply Finset.sum_le_sum; intro i hi
      have : i ∈ T := (Finset.mem_sdiff.mp hi).1
      simp only [high, if_pos this]; exact (hy i).1
    have b : (∑ i ∈ S \ T, y i) ≤ (∑ i ∈ S \ T, high i) := by
      apply Finset.sum_le_sum; intro i hi
      have : i ∉ T := (Finset.mem_sdiff.mp hi).2
      simp only [high, if_neg this]; exact (hy i).2
    split_ifs with h1 h2 <;> omega

