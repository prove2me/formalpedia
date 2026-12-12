-- Prove2me | solution 1 for MindUpload.ChecksumParity.exactThreeShardChecksumRepairBudget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:37:15.675327+00:00
-- url     : https://prove2.me/submissions/d0f126e4-4240-4935-9e96-d8527f81d259

import Mathlib.Tactic.Ring

theorem solution (S D B : ℤ) :
    let C : ℤ → ℤ := fun e => max e (-e)
    (∃ x y z : ℤ, x+y+z=S ∧ z-x=D ∧ C x+C y+C z ≤ B) ↔
      max (C S) (C D + (if (S-D)%2=0 then 0 else 1)) ≤ B := by
  intro C
  simp only [C]
  constructor
  · rintro ⟨x, y, z, h1, h2, h3⟩
    have hS : max S (-S) ≤ max x (-x) + max y (-y) + max z (-z) := by
      subst h1
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
        simp [max_def, abs_of_nonneg, *] <;> split_ifs <;> omega
    have hD : max D (-D) + (if (S-D)%2=0 then 0 else 1) ≤ max x (-x) + max y (-y) + max z (-z) := by
      split_ifs with hp
      · subst h2
        rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
          simp only [max_def] <;> split_ifs <;> omega
      · have : (S - D) % 2 ≠ 0 := hp
        rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
          simp only [max_def] <;> split_ifs <;> omega
    exact max_le (by omega) (by omega)
  · intro h
    have h1 := (max_le_iff.mp h).1
    have h2 := (max_le_iff.mp h).2
    by_cases hp : (S - D) % 2 = 0
    · -- x = (S-D)/2 - y... choose y=0: x+z=S, z-x=D
      refine ⟨(S-D)/2, 0, (S+D)/2, by omega, by omega, ?_⟩
      simp only [hp, if_true] at h2
      simp only [max_def] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    · rw [if_neg hp] at h2
      have hq : (S - D - 1) % 2 = 0 := by omega
      by_cases hs : 0 ≤ S
      · refine ⟨(S-D-1)/2, 1, (S+D-1)/2, by omega, by omega, ?_⟩
        simp only [max_def] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> omega
      · refine ⟨(S-D+1)/2, -1, (S+D+1)/2, by omega, by omega, ?_⟩
        simp only [max_def] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> omega
