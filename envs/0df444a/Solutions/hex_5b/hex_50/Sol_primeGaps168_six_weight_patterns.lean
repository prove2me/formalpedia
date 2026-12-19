-- Prove2me | solution 1 for primeGaps168_six_weight_patterns
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:50:28.315763+00:00
-- url     : https://prove2.me/submissions/39f9e4e1-a10c-43ef-88f2-ba48a3436f4e

import Mathlib
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem solution (w : Fin 6 → ℕ) (s : Fin 6 → ℝ)
    (hw : w = ![1,1,1,1,1,4] ∨ w = ![1,1,1,1,2,3] ∨ w = ![1,1,1,2,2,2]) :
    (∑ D ∈ (univ : Finset (Fin 6)).powerset,
      if ∑ i ∈ D, w i ≤ 4 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if (∑ i ∈ D, w i) = 5 ∧ ∃ i ∈ D, w i = 1 then
        (![0,0,145,-367,548,-1415,0] : Fin 7 → ℝ) (Fin.ofNat 7 D.card) / 1000
      else 0) =
    if w 5 = 4 then -0.69 - ∑ i, s i + 2*s 5
    else if w 5 = 3 then -0.01 + ∑ i, s i + 2*s 4 - 4*s 5
    else -1.659 - ∑ i, s i + 4*(s 0+s 1+s 2) := by
  let P := (univ : Finset (Fin 6)).powerset
  let C (D : Finset (Fin 6)) : ℤ :=
    if ∑ i ∈ D, w i ≤ 4 then (-1)^D.card * 1000
    else if (∑ i ∈ D, w i) = 5 ∧ ∃ i ∈ D, w i = 1 then
      (![0,0,145,-367,548,-1415,0] : Fin 7 → ℤ) (Fin.ofNat 7 D.card)
    else 0
  let B (i : Fin 6) (D : Finset (Fin 6)) : ℤ :=
    if (∑ j ∈ D, w j) ≤ 4 ∧ i ∈ D then -((-1)^D.card) else 0
  have counts : (∑ D ∈ P, C D) = (if w 5 = 4 then -690 else if w 5 = 3 then -10 else -1659) ∧
      ∀ i, (∑ D ∈ P, B i D) = (if w 5 = 4 then ![-1,-1,-1,-1,-1,1] i
        else if w 5 = 3 then ![1,1,1,1,3,-3] i else ![3,3,3,-1,-1,-1] i) := by
    rcases hw with rfl|rfl|rfl <;> decide +revert +kernel
  have pt (D : Finset (Fin 6)) :
      (if ∑ i ∈ D, w i ≤ 4 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if (∑ i ∈ D, w i) = 5 ∧ ∃ i ∈ D, w i = 1 then
        (![0,0,145,-367,548,-1415,0] : Fin 7 → ℝ) (Fin.ofNat 7 D.card) / 1000
      else 0) = (C D:ℝ)/1000 + ∑ i, (B i D:ℝ)*s i := by
    by_cases h : (∑ i ∈ D, w i) ≤ 4
    · have eq : ∑ i, (B i D:ℝ)*s i = -((-1:ℝ)^D.card) * ∑ i ∈ D, s i := by
        simp [B,h,ite_mul,mul_sum]
      rw [eq]
      simp [C,h]
      ring
    · have e (j : Fin 7) : ((![0,0,145,-367,548,-1415,0] : Fin 7 → ℤ) j : ℝ) =
          (![0,0,145,-367,548,-1415,0] : Fin 7 → ℝ) j := by fin_cases j <;> norm_num
      simp [C,B,h,e]
      split <;> simp
  simp_rw [pt]
  rw [sum_add_distrib,← sum_div,sum_comm (s := (univ : Finset (Fin 6)).powerset) (t := univ)]
  simp_rw [← sum_mul,← Int.cast_sum]
  change ((∑ D ∈ P, C D : ℤ) : ℝ)/1000 + ∑ i, ((∑ D ∈ P, B i D : ℤ) : ℝ)*s i = _
  simp_rw [counts.1,counts.2]
  by_cases h : w 5 = 4
  · norm_num [h,Fin.sum_univ_succ]
    ring!
  by_cases g : w 5 = 3 <;> norm_num [h,g,Fin.sum_univ_succ] <;> ring!
