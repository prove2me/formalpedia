-- Prove2me | solution 1 for MindUploadingTheory.memory_energy_strict_descent
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:25:14.013912+00:00
-- url     : https://prove2.me/submissions/2f248e1a-1721-4827-90cf-14712f314acd

import Mathlib
import Definitions.hex_1d.hex_cd.Def_MUT_AssociativeMemory
open scoped BigOperators

theorem energy_update_aux {n : ℕ}
    (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (x : Fin n → Bool) (i : Fin n) (v : Bool) :
    MindUploadingTheory.memoryEnergy W theta (Function.update x i v) =
      MindUploadingTheory.memoryEnergy W theta x
        - (MindUploadingTheory.memorySpin v - MindUploadingTheory.memorySpin (x i)) *
          MindUploadingTheory.memoryField W theta x i := by
  classical
  unfold MindUploadingTheory.memoryEnergy MindUploadingTheory.memoryField
  set σ := MindUploadingTheory.memorySpin
  set d := σ v - σ (x i) with hd
  have hs : ∀ a, σ (Function.update x i v a) = σ (x a) + (if a = i then d else 0) := by
    intro a
    by_cases h : a = i
    · subst h; simp [hd]
    · simp [h, Function.update_of_ne h]
  simp_rw [hs]
  have t1 : ∑ a, ∑ b, W a b * (σ (x a) + (if a = i then d else 0)) * (σ (x b) + (if b = i then d else 0))
      = ∑ a, ∑ b, W a b * σ (x a) * σ (x b) + d * ∑ b, W i b * σ (x b) + d * ∑ a, W i a * σ (x a) := by
    have : ∀ a b, W a b * (σ (x a) + (if a = i then d else 0)) * (σ (x b) + (if b = i then d else 0))
        = W a b * σ (x a) * σ (x b) + (if a = i then W a b * σ (x b) * d else 0)
          + (if b = i then W a b * σ (x a) * d else 0) + (if a = i then (if b = i then W a b * d * d else 0) else 0) := by
      intro a b
      by_cases ha : a = i
      · by_cases hb : b = i
        · subst ha; subst hb; simp; ring
        · subst ha; simp [hb]; ring
      · by_cases hb : b = i
        · subst hb; simp [ha]; ring
        · simp [ha, hb]
    simp_rw [this, Finset.sum_add_distrib]
    have h2 : ∑ a, ∑ b, (if a = i then W a b * σ (x b) * d else 0) = d * ∑ b, W i b * σ (x b) := by
      rw [Finset.sum_eq_single i (by intro a _ h; simp [h]) (by simp)]
      simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    have h3 : ∑ a, ∑ b, (if b = i then W a b * σ (x a) * d else 0) = d * ∑ a, W i a * σ (x a) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; rw [hW i a]; ring
    have h4 : ∑ a, ∑ b, (if a = i then (if b = i then W a b * d * d else 0) else 0) = 0 := by
      rw [Finset.sum_eq_single i (by intro a _ h; simp [h]) (by simp)]
      simp [hdiag]
    rw [h2, h3, h4]; ring
  have t2 : ∑ a, theta a * (σ (x a) + (if a = i then d else 0)) = ∑ a, theta a * σ (x a) + theta i * d := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [t1, t2]
  ring

theorem solution (n : ℕ)
    (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (x : Fin n → Bool) (i : Fin n) (hchange : MindUploadingTheory.memoryUpdate W theta i x ≠ x) :
    MindUploadingTheory.memoryEnergy W theta (MindUploadingTheory.memoryUpdate W theta i x) <
      MindUploadingTheory.memoryEnergy W theta x := by
  unfold MindUploadingTheory.memoryUpdate at hchange ⊢
  rw [energy_update_aux W theta hW hdiag]
  set f := MindUploadingTheory.memoryField W theta x i with hf
  have key : ∀ v : Bool, Function.update x i v ≠ x → 
      0 < (MindUploadingTheory.memorySpin v - MindUploadingTheory.memorySpin (x i)) * f →
      True := fun _ _ _ => trivial
  by_cases h1 : 0 < f
  · rw [if_pos h1] at hchange ⊢
    have hx : x i = false := by
      by_contra h; apply hchange; simp at h; ext a; by_cases ha : a = i
      · subst ha; simp [h]
      · simp [Function.update_of_ne ha]
    rw [hx]; simp [MindUploadingTheory.memorySpin]; linarith
  · by_cases h2 : f < 0
    · rw [if_neg h1, if_pos h2] at hchange ⊢
      have hx : x i = true := by
        by_contra h; apply hchange; simp at h; ext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [Function.update_of_ne ha]
      rw [hx]; simp [MindUploadingTheory.memorySpin]; linarith
    · rw [if_neg h1, if_neg h2] at hchange
      exact absurd (by simp) hchange
