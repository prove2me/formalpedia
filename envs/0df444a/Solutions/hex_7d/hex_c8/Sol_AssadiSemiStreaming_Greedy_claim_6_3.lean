-- Prove2me | solution 1 for AssadiSemiStreaming.Greedy.claim_6_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T21:11:53.347473+00:00
-- url     : https://prove2.me/submissions/a01799df-3054-4efd-9cbd-3da25339e98d

import Definitions.hex_d7.hex_a2.Def_AssadiSemiStreaming_Greedy_Construction

open AssadiSemiStreaming.Greedy

noncomputable def wrefl (m : ℕ) (x : WalkLabel m) : WalkLabel m := fun i =>
  if i.val < 2 then x i else ⟨alphabetSize m - 1 - (x i).val, by have := (x i).isLt; omega⟩

lemma refl_refl (m : ℕ) (x : WalkLabel m) : wrefl m (wrefl m x) = x := by
  funext i
  unfold wrefl
  by_cases h : i.val < 2
  · simp [h]
  · simp only [h, if_false]
    ext; simp only
    have := (x i).isLt; omega

lemma alpha_even (m : ℕ) : alphabetSize m % 2 = 0 := by
  unfold alphabetSize; simp [Nat.mul_assoc, Nat.mul_mod_right]

lemma coord_refl_small (m : ℕ) (x : WalkLabel m) (i : ℕ) (hi : i ≤ 2) :
    coordinate (wrefl m x) i = coordinate x i := by
  unfold coordinate wrefl
  by_cases h1 : i - 1 < labelLength m
  · rw [dif_pos h1, dif_pos h1]
    have h2 : (⟨i - 1, h1⟩ : Fin (labelLength m)).val < 2 := by simp only; omega
    rw [if_pos h2]
  · rw [dif_neg h1, dif_neg h1]

lemma coord_refl_big (m : ℕ) (x : WalkLabel m) (i : ℕ) (hi : 3 ≤ i) (hP : i - 1 < labelLength m) :
    coordinate (wrefl m x) i = alphabetSize m + 1 - coordinate x i ∧ 1 ≤ coordinate x i ∧
      coordinate x i ≤ alphabetSize m := by
  unfold coordinate wrefl
  rw [dif_pos hP, dif_pos hP]
  have h2 : ¬ (i - 1 < 2) := by omega
  simp only [h2, if_false]
  have := (x ⟨i - 1, hP⟩).isLt
  refine ⟨?_, by omega, by omega⟩
  omega

lemma startState_refl (m : ℕ) (x : WalkLabel m) : startState m (wrefl m x) = startState m x := by
  unfold startState; rw [coord_refl_small m x 1 (by norm_num)]

lemma delay_refl (m : ℕ) (x : WalkLabel m) : delay m (wrefl m x) = delay m x := by
  unfold delay; rw [coord_refl_small m x 2 (by norm_num)]

lemma ds_refl (m : ℕ) (x : WalkLabel m) :
    delayedState m true (wrefl m x) = delayedState m false x := by
  funext t
  induction t with
  | zero => simp only [delayedState, startState_refl]
  | succ t ih =>
    simp only [delayedState, ih, delay_refl]
    by_cases hA : t < delay m x ∨ delayBound m + lengthBound m ≤ t ∨
        delayedState m false x t = 0 ∨ delayedState m false x t = 2 * m
    · rw [if_pos hA, if_pos hA]
    · rw [if_neg hA, if_neg hA]
      simp only [not_or, not_lt, not_le] at hA
      have hd : 1 ≤ delay m x := by unfold delay; exact Nat.le_add_left 1 _
      have hP : t + 2 - 1 < labelLength m := by unfold labelLength; omega
      obtain ⟨e, l1, l2⟩ := coord_refl_big m x (t + 2) (by omega) hP
      have hC := alpha_even m
      have hiff : (coordinate (wrefl m x) (t+2) ≤ alphabetSize m / 2) ↔
          ¬ (coordinate x (t+2) ≤ alphabetSize m / 2) := by rw [e]; omega
      by_cases hc : coordinate x (t+2) ≤ alphabetSize m / 2
      · have : ¬ coordinate (wrefl m x) (t+2) ≤ alphabetSize m / 2 := fun h => hiff.mp h hc
        simp [hc, this]
      · have : coordinate (wrefl m x) (t+2) ≤ alphabetSize m / 2 := hiff.mpr hc
        simp [hc, this]

lemma wm_refl (m : ℕ) (x : WalkLabel m) :
    walkMaximum m true (wrefl m x) = walkMaximum m false x := by
  unfold walkMaximum; rw [ds_refl]

theorem solution (m : ℕ) (hm : 1 ≤ m) (j t : ℕ)
    (hj : 1 ≤ j) (hjm : j < 2 * m) (ht : 1 ≤ t)
    (htop : t ≤ delayBound m + lengthBound m) :
    (bucket m false j t).card = (bucket m true j t).card := by
  classical
  have key : ∀ x, x ∈ bucket m false j t ↔ wrefl m x ∈ bucket m true j t := by
    intro x
    unfold bucket
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold maximumTime
    rw [ds_refl, delay_refl, wm_refl]
  refine Finset.card_nbij' (wrefl m) (wrefl m) ?_ ?_ ?_ ?_
  · intro x hx; exact (key x).mp hx
  · intro y hy; exact (key (wrefl m y)).mpr (by rw [refl_refl]; exact hy)
  · intro x _; exact refl_refl m x
  · intro y _; exact refl_refl m y
