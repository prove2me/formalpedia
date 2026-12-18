-- Prove2me | solution 1 for StationaryBipMatching.subset_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:16.009756+00:00
-- url     : https://prove2.me/submissions/0b85cb2f-0eb0-44b9-bb49-478ea3b58ab1

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Finset Real

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    (∀ A : Finset ι, ∑ i ∈ A, v i ≤ 1 - exp (-(∑ i ∈ A, w i))) ↔
      ∀ j : ι, let B := univ.filter (fun i => v j / w j ≤ v i / w i)
               ∑ i ∈ B, v i ≤ 1 - exp (-(∑ i ∈ B, w i)) := by
  classical
  constructor
  · intro h j
    apply h
  intro h A
  let t := exp (-(∑ i ∈ A, w i))
  let B := univ.filter (fun i => t ≤ v i / w i)
  have lin : (∑ i ∈ A, (v i - t*w i)) ≤ ∑ i ∈ B, (v i - t*w i) := by
    have eqA : A = univ.filter (fun i => i ∈ A) := by ext; simp
    nth_rw 1 [eqA]
    unfold B
    rw [sum_filter,sum_filter]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ A <;> by_cases ht : t ≤ v i / w i <;> simp [hi,ht]
    · exact (div_le_iff₀ (hw i)).mp (le_of_lt (lt_of_not_ge ht))
    · exact (le_div_iff₀ (hw i)).mp ht
  have cut : (∑ i ∈ B, v i) ≤ 1 - exp (-(∑ i ∈ B, w i)) := by
    by_cases hb : B.Nonempty
    · obtain ⟨j,hj,hmin⟩ := B.exists_min_image (fun i => v i / w i) hb
      have eqB : B = univ.filter (fun i => v j / w j ≤ v i / w i) := by
        ext i
        simp only [mem_filter,mem_univ,true_and]
        constructor
        · exact fun hi => hmin i hi
        · exact fun hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans hi⟩
      rw [eqB]
      exact h j
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  have tan := Real.add_one_le_exp ((∑ i ∈ A, w i) - ∑ i ∈ B, w i)
  have tan' := mul_le_mul_of_nonneg_left tan (le_of_lt (Real.exp_pos (-(∑ i ∈ A, w i))))
  rw [← Real.exp_add, show -(∑ i ∈ A, w i) + ((∑ i ∈ A, w i) - ∑ i ∈ B, w i) = -(∑ i ∈ B, w i) by ring] at tan'
  simp only [sum_sub_distrib, ← mul_sum] at lin
  dsimp [t] at lin
  linarith only [lin,cut,tan']
