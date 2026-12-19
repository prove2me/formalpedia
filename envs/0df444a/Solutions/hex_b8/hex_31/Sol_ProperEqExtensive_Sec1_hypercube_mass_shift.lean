-- Prove2me | solution 1 for ProperEqExtensive.Sec1.hypercube_mass_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:07:29.867619+00:00
-- url     : https://prove2.me/submissions/157afd6c-2999-49da-a933-68a73bd195ea

import Mathlib

namespace ProperEqExtensive.HMS

variable {d : ℕ}

lemma sum_single (g : Fin d → ℝ) (h : Finset (Fin d) → ℝ) :
    ∑ A : Finset (Fin d), (∑ i, (if A = {i} then g i else 0)) * h A = ∑ i, g i * h {i} := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ite_mul]

lemma sum_inner (η : Finset (Fin d) → ℝ) :
    ∑ i, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B =
      ∑ B : Finset (Fin d), if 2 ≤ B.card then (B.card : ℝ) * η B else 0 := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  by_cases hB : 2 ≤ B.card
  · simp only [hB, and_true, if_true]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  · simp [hB]

theorem main (x : Fin d → ℝ) (η : Finset (Fin d) → ℝ)
    (lam : Finset (Fin d) → ℝ)
    (hlam : ∀ A, lam A =
      (if 2 ≤ A.card then η A else 0)
        - ∑ i, (if A = {i} then
            (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B) - x i
            else 0)
        + (if A = ∅ then
            1 - ∑ i, x i + ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
              ((B.card : ℝ) - 1) * η B
            else 0)) :
    (∑ A, lam A = 1) ∧ (∀ k, ∑ A, lam A * (if k ∈ A then 1 else 0) = x k) ∧
      ∀ u : Fin d → ℝ, (∀ k, u k ≤ 0) → ∀ A : Finset (Fin d), ∀ i ∈ A, ∑ k ∈ A, u k ≤ u i := by
  set S : Fin d → ℝ := fun i =>
    ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B with hS
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hlam]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 := sum_single (fun i => S i - x i) (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin d)), if_pos (Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib]
    have h2 : ∑ i, S i = ∑ B : Finset (Fin d), if 2 ≤ B.card then (B.card : ℝ) * η B else 0 :=
      sum_inner η
    rw [h2, Finset.sum_filter]
    have h3 : ∑ B : Finset (Fin d), (if 2 ≤ B.card then ((B.card : ℝ) - 1) * η B else 0) =
        (∑ B : Finset (Fin d), if 2 ≤ B.card then (B.card : ℝ) * η B else 0) -
          ∑ B : Finset (Fin d), if 2 ≤ B.card then η B else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      split_ifs <;> ring
    rw [h3]; ring
  · intro k
    simp_rw [hlam, add_mul, sub_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 := sum_single (fun i => S i - x i) (fun A => if k ∈ A then (1:ℝ) else 0)
    rw [h1]
    have h4 : ∀ C : ℝ, ∑ A : Finset (Fin d), (if A = ∅ then C else 0) *
        (if k ∈ A then (1:ℝ) else 0) = 0 := by
      intro C
      refine Finset.sum_eq_zero (fun A _ => ?_)
      by_cases hA : A = ∅
      · subst hA; simp
      · simp [hA]
    rw [h4]
    have h5 : ∑ i, (S i - x i) * (if k ∈ ({i} : Finset (Fin d)) then (1:ℝ) else 0) = S k - x k := by
      simp only [Finset.mem_singleton, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp
    rw [h5]
    have h6 : ∑ A : Finset (Fin d), (if 2 ≤ A.card then η A else 0) * (if k ∈ A then (1:ℝ) else 0) =
        S k := by
      simp only [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      by_cases h1 : k ∈ A <;> by_cases h2 : 2 ≤ A.card <;> simp [h1, h2]
    rw [h6]; ring
  · intro u hu A i hi
    rw [← Finset.add_sum_erase A u hi]
    have : ∑ k ∈ A.erase i, u k ≤ 0 := Finset.sum_nonpos (fun k _ => hu k)
    linarith

end ProperEqExtensive.HMS

theorem solution (d : ℕ) (x : Fin d → ℝ) (η : Finset (Fin d) → ℝ)
    (lam : Finset (Fin d) → ℝ)
    (hlam : ∀ A, lam A =
      (if 2 ≤ A.card then η A else 0)
        - ∑ i, (if A = {i} then
            (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B) - x i
            else 0)
        + (if A = ∅ then
            1 - ∑ i, x i + ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
              ((B.card : ℝ) - 1) * η B
            else 0)) :
    (∑ A, lam A = 1) ∧ (∀ k, ∑ A, lam A * (if k ∈ A then 1 else 0) = x k) ∧
      ∀ u : Fin d → ℝ, (∀ k, u k ≤ 0) → ∀ A : Finset (Fin d), ∀ i ∈ A, ∑ k ∈ A, u k ≤ u i :=
  ProperEqExtensive.HMS.main x η lam hlam
