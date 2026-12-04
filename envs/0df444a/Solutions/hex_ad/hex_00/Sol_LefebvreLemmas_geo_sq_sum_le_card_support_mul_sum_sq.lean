-- Prove2me | solution 1 for LefebvreLemmas.geo_sq_sum_le_card_support_mul_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:00:36.460111+00:00
-- url     : https://prove2.me/submissions/f579446f-ef63-4229-a5e5-fbc532b0a0a8

import Mathlib

set_option autoImplicit false

universe u
theorem solution {ι : Type u} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.filter (fun i => x i ≠ 0)).card * ∑ i ∈ s, x i ^ 2 := by
  classical
  let S := s.filter (fun i => x i ≠ 0)
  have hz {i} (hi : i ∈ s) (h : i ∉ S) : x i = 0 := by simpa [S, hi] using h
  have H₁ : ∑ i ∈ S, x i = ∑ i ∈ s, x i := Finset.sum_subset (Finset.filter_subset _ _) (fun i hi h => hz hi h)
  have H₂ : ∑ i ∈ S, x i ^ 2 = ∑ i ∈ s, x i ^ 2 := Finset.sum_subset (Finset.filter_subset _ _) (fun i hi h => by simp [hz hi h])
  have H := sq_sum_le_card_mul_sum_sq (s := S) (f := x)
  rw [H₁, H₂] at H
  exact H
