-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_31_complement_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:57:56.601133+00:00
-- url     : https://prove2.me/submissions/45609b46-ad1c-4c02-9f6c-6dd6eeb64f0b

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem solution (N : ℕ) (hN : Odd N) :
    (∀ α : ℂ, α ^ N = 1 → α ^ 2 = 1 → α = 1) ∧
    (∀ p t : ℂ, p ≠ 0 → t = p → t / p = 1) ∧
    (∀ p α : ℂ, p ≠ 0 → α ^ N = 1 →
      -(p * 1 * α⁻¹) = -(p * α) → α = 1 ∧ -(p * α) = -p) := by
  have root : ∀ α : ℂ, α ^ N = 1 → α ^ 2 = 1 → α = 1 := by
    intro α hN1 h2
    obtain ⟨k, rfl⟩ := hN
    have : α ^ (2 * k + 1) = (α ^ 2) ^ k * α := by ring
    rw [this, h2, one_pow, one_mul] at hN1
    exact hN1
  refine ⟨root, ?_, ?_⟩
  · intro p t hp ht; rw [ht, div_self hp]
  · intro p α hp hα h
    have hα0 : α ≠ 0 := by
      rintro rfl
      obtain ⟨k, rfl⟩ := hN
      simp at hα
    have h2 : α ^ 2 = 1 := by
      have h' : p * α⁻¹ = p * α := by linear_combination -h
      have h'' : α⁻¹ = α := mul_left_cancel₀ hp h'
      have : α * α⁻¹ = α * α := by rw [h'']
      rw [mul_inv_cancel₀ hα0] at this
      rw [pow_two]; exact this.symm
    have h1 := root α hα h2
    exact ⟨h1, by rw [h1, mul_one]⟩
