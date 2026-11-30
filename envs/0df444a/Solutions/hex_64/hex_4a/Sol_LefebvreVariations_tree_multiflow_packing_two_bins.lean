-- Prove2me | solution 1 for LefebvreVariations.tree_multiflow_packing_two_bins
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:05:30.65438+00:00
-- url     : https://prove2.me/submissions/c65e8007-5d40-461c-98ac-c7ef4ceadfbb

import Mathlib


theorem solution {I : Type*} [Fintype I] (s : I → ℕ)
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ 6) (htot : ∑ i, s i ≤ 4 * 2 + 2) :
    ∃ β : I → Fin 2, ∀ k : Fin 2, ∑ i ∈ Finset.univ.filter (fun i => β i = k), s i ≤ 6 := by
  classical
  -- S: a subset of total ≤ 6 with maximal total
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset I).powerset.filter (fun T => ∑ i ∈ T, s i ≤ 6))
    (fun T => ∑ i ∈ T, s i) ⟨∅, by simp⟩
  have hS : ∑ i ∈ S, s i ≤ 6 := (Finset.mem_filter.1 hSmem).2
  have hsplit : ∑ i ∈ S, s i + ∑ i ∈ Sᶜ, s i = ∑ i, s i := Finset.sum_add_sum_compl S s
  have hT : ∑ i ∈ Sᶜ, s i ≤ 6 := by
    by_contra hT
    rw [not_le] at hT
    obtain ⟨j, hj⟩ : (Sᶜ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hT
    have hjS : j ∉ S := Finset.mem_compl.1 hj
    have h1 : s j ≤ ∑ i ∈ S, s i := by
      have := hSmax {j} (by simp [(hs j).2])
      simpa using this
    have h2 : ¬ (s j + ∑ i ∈ S, s i ≤ 6) := by
      intro h
      have := hSmax (insert j S) (by simp [Finset.sum_insert hjS, h])
      rw [Finset.sum_insert hjS] at this
      have := (hs j).1
      omega
    omega
  refine ⟨fun i => if i ∈ S then 0 else 1, fun k => ?_⟩
  match k with
  | 0 =>
    have : Finset.univ.filter (fun i => (if i ∈ S then (0 : Fin 2) else 1) = 0) = S := by
      ext i; by_cases h : i ∈ S <;> simp [h]
    rw [this]; exact hS
  | 1 =>
    have : Finset.univ.filter (fun i => (if i ∈ S then (0 : Fin 2) else 1) = 1) = Sᶜ := by
      ext i; by_cases h : i ∈ S <;> simp [h]
    rw [this]; exact hT
