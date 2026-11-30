-- Prove2me | solution 1 for FoundationsML.ModelSelection.polynomial_feature_linear_functions_dense
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:39:25.922158+00:00
-- url     : https://prove2.me/submissions/ad1f0bbe-3ab3-42e4-a02d-67ce61ec63a6

import Mathlib

open Set

theorem solution (a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Fin N → ℝ), ∀ x ∈ Icc a b, |f x - ∑ i : Fin N, w i * x ^ (i : ℕ)| < ε := by
  let g : C(Icc a b, ℝ) := ⟨(Icc a b).domRestrict f, hf.domRestrict⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap a b g ε hε
  refine ⟨p.natDegree + 1, fun i => p.coeff i, fun x hx => ?_⟩
  have h1 := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc a b) - g) ⟨x, hx⟩
  have h2 : (p.toContinuousMapOn (Icc a b) - g) ⟨x, hx⟩ = p.eval x - f x := by
    simp [g]
  rw [h2, Real.norm_eq_abs] at h1
  have h3 : p.eval x = ∑ i : Fin (p.natDegree + 1), p.coeff i * x ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]
  rw [← h3, abs_sub_comm]
  exact lt_of_le_of_lt h1 hp
