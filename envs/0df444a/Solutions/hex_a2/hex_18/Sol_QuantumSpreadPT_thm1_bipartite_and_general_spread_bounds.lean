-- Prove2me | solution 1 for QuantumSpreadPT.thm1_bipartite_and_general_spread_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:02:46.101313+00:00
-- url     : https://prove2.me/submissions/bd7eeba1-158b-4325-b92c-e33695b7e7e8

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem solution (a b n : Int) :
    ((a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) ∧ 0 ≤ (a - b) * (a - b)) ∧
    (n ≥ 6 → 4 * n * n < 3 * (2 * n * n - 4 * n + 3)) ∧
    (n ≥ 1 → 2 * (n - 1) * (n - 1) < 2 * n * n - 4 * n + 3) ∧
    (n ≥ 1 → 2 * (2 * n * n - 2 * n) < (2 * n - 1) * (2 * n - 1)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    have h4 : 4 * a * b = 4 * (a * b) := Int.mul_assoc 4 a b
    omega
  · by_cases h : 0 ≤ a - b
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(a - b) := by omega
      have eq : (a - b) * (a - b) = (-(a - b)) * (-(a - b)) := (Int.neg_mul_neg (a - b) (a - b)).symm
      rw [eq]
      exact Int.mul_nonneg h' h'
  · intro hn
    have hu : n - 6 ≥ 0 := by omega
    have hsub : n = (n - 6) + 6 := by omega
    generalize n - 6 = u at *
    subst hsub
    have hsq : (u + 6) * (u + 6) = u * u + 12 * u + 36 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h1 : 4 * (u + 6) * (u + 6) = 4 * ((u + 6) * (u + 6)) := Int.mul_assoc 4 (u + 6) (u + 6)
    have h2 : 2 * (u + 6) * (u + 6) = 2 * ((u + 6) * (u + 6)) := Int.mul_assoc 2 (u + 6) (u + 6)
    have hnn : 0 ≤ u * u := Int.mul_nonneg hu hu
    rw [h1, h2, hsq]; omega
  · intro _
    have h1 : (n - 1) * (n - 1) = n * n - 2 * n + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : 2 * (n - 1) * (n - 1) = 2 * ((n - 1) * (n - 1)) := Int.mul_assoc 2 (n - 1) (n - 1)
    have h3 : 2 * n * n = 2 * (n * n) := Int.mul_assoc 2 n n
    rw [h2, h1, h3]; omega
  · intro _
    have h1 : (2 * n - 1) * (2 * n - 1) = 4 * (n * n) - 4 * n + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p1 : 2 * n * (2 * n) = 4 * (n * n) := by
        rw [Int.mul_assoc 2 n (2 * n), Int.mul_left_comm n 2 n, ← Int.mul_assoc 2 2 (n * n)]; rfl
      omega
    have h2 : 2 * n * n = 2 * (n * n) := Int.mul_assoc 2 n n
    rw [h1, h2]; omega
