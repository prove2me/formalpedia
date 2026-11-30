-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_12_loads
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:29.559427+00:00
-- url     : https://prove2.me/submissions/3c6b0a5f-5537-40b5-ab9f-f8adca2ebb1d

import Mathlib

open Finset

theorem solution {V : Type} [Fintype V] [DecidableEq V] (z : V) (y : Finset V → ℝ) (ρ : V → V → ℝ)
    (hy : ∀ A, 0 ≤ y A) (hz : ∀ A, y A ≠ 0 → z ∉ A)
    (hρ : ∀ u v, ρ u v = ∑ A, if (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A) then y A else 0)
    (R : Finset (V × V))
    (hforest : ∀ A, y A ≠ 0 → (R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card + 1 ≤ A.card) :
    (∀ u, ρ z u = ∑ A, if u ∈ A then y A else 0) ∧
    (∀ u v, (ρ z u + ρ z v - ρ u v) / 2 = ∑ A, if u ∈ A ∧ v ∈ A then y A else 0) ∧
    (∀ u v, 0 ≤ (ρ z u + ρ z v - ρ u v) / 2 ∧ (ρ z u + ρ z v - ρ u v) / 2 ≤ ρ z u ∧
      (ρ z u + ρ z v - ρ u v) / 2 ≤ ρ z v) ∧
    ∑ A, y A ≤ ∑ u ∈ Finset.univ.erase z, ρ z u - ∑ e ∈ R, (ρ z e.1 + ρ z e.2 - ρ e.1 e.2) / 2 := by
  classical
  -- h_u
  have hh : ∀ u, ρ z u = ∑ A, if u ∈ A then y A else 0 := by
    intro u; rw [hρ]; apply sum_congr rfl; intro A _
    by_cases hyA : y A = 0
    · simp [hyA]
    · have hzA := hz A hyA
      by_cases hu : u ∈ A <;> simp [hzA, hu]
  -- g_uv
  have hg : ∀ u v, (ρ z u + ρ z v - ρ u v) / 2 = ∑ A, if u ∈ A ∧ v ∈ A then y A else 0 := by
    intro u v
    rw [hh u, hh v, hρ u v, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    apply sum_congr rfl; intro A _
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]
  refine ⟨hh, hg, ?_, ?_⟩
  · intro u v
    rw [hg u v, hh u, hh v]
    refine ⟨sum_nonneg fun A _ => by split_ifs <;> simp [hy A], ?_, ?_⟩
    · apply sum_le_sum; intro A _
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv, hy A]
    · apply sum_le_sum; intro A _
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv, hy A]
  · -- weight inequality
    have hH : ∑ u ∈ univ.erase z, ρ z u = ∑ A, y A * (A.card : ℝ) := by
      simp_rw [hh]
      rw [sum_comm]
      apply sum_congr rfl; intro A _
      by_cases hyA : y A = 0
      · simp [hyA]
      · have hzA := hz A hyA
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        congr 1; ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨fun hu => hzA (hu ▸ h), h⟩
    have hG : ∑ e ∈ R, (ρ z e.1 + ρ z e.2 - ρ e.1 e.2) / 2
        = ∑ A, y A * ((R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card : ℝ) := by
      simp_rw [hg]
      rw [sum_comm]
      apply sum_congr rfl; intro A _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hH, hG, ← sum_sub_distrib]
    apply sum_le_sum; intro A _
    by_cases hyA : y A = 0
    · simp [hyA]
    · have h1 := hforest A hyA
      have h1' : ((R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card : ℝ) + 1 ≤ A.card := by
        exact_mod_cast h1
      nlinarith [hy A]
