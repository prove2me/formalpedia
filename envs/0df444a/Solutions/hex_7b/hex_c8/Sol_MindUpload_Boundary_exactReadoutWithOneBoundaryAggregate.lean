-- Prove2me | solution 1 for MindUpload.Boundary.exactReadoutWithOneBoundaryAggregate
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T08:36:16.731769+00:00
-- url     : https://prove2.me/submissions/941f49e4-7672-4131-85a0-53ee622d1426

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

theorem solution {I : Type*}
    (s : Finset I) (a c : I → ℝ) (E w : ℝ)
    (hA : 0 < ∑ i ∈ s, (a i)^2) (hE : 0 ≤ E) :
    let lambda := (∑ i ∈ s, a i * c i) / (∑ i ∈ s, (a i)^2)
    let p : I → ℝ := fun i => c i - lambda*a i
    let P := ∑ i ∈ s, (p i)^2
    (∃ z : I → ℝ,
      (∑ i ∈ s, a i*z i) = 0 ∧ (∑ i ∈ s, (z i)^2) ≤ E ∧
      (∑ i ∈ s, c i*z i) = w) ↔ w^2 ≤ P*E := by
  classical
  dsimp only
  -- Name the aggregate quantities appearing in the statement.
  set A2 : ℝ := ∑ i ∈ s, (a i)^2 with hA2
  set AC : ℝ := ∑ i ∈ s, a i * c i with hAC
  set lam : ℝ := AC / A2 with hlam
  set p : I → ℝ := fun i => c i - lam * a i with hp
  set P : ℝ := ∑ i ∈ s, (p i)^2 with hP
  have hA2pos : 0 < A2 := by rw [hA2]; exact hA
  have hA2ne : A2 ≠ 0 := ne_of_gt hA2pos
  have hlamA2 : lam * A2 = AC := by
    rw [hlam]
    exact div_mul_cancel₀ AC hA2ne
  have hPnonneg : 0 ≤ P := by
    rw [hP]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (p i))
  -- The projection residual p is orthogonal to a:  sum a_i * p_i = 0.
  have hsum_ap : ∑ i ∈ s, a i * p i = 0 := by
    have h1 : ∑ i ∈ s, a i * p i = ∑ i ∈ s, (a i * c i - lam * (a i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hp]
      ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hAC, ← hA2, hlamA2]
    ring
  -- Two evaluations:  sum c_i * p_i = P  and  sum p_i^2 = P.
  have hsum_cp : ∑ i ∈ s, c i * p i = P := by
    have h1 : ∑ i ∈ s, c i * p i = (∑ i ∈ s, (c i)^2) - lam * AC := by
      have h1a : ∑ i ∈ s, c i * p i = ∑ i ∈ s, ((c i)^2 - lam * (a i * c i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hp]
        ring
      rw [h1a, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hAC]
    have h2 : ∑ i ∈ s, (p i)^2 = (∑ i ∈ s, (c i)^2) - lam * AC := by
      have h3 : ∑ i ∈ s, (p i)^2
          = ∑ i ∈ s, ((c i)^2 - 2 * lam * (a i * c i) + lam^2 * (a i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hp]
        ring
      rw [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hAC, ← hA2]
      have h4 : lam^2 * A2 = lam * AC := by
        calc lam^2 * A2 = lam * (lam * A2) := by ring
          _ = lam * AC := by rw [hlamA2]
      rw [h4]
      ring
    rw [hP, h1, h2]
  constructor
  · -- (->) Cauchy-Schwarz on the residual.
    rintro ⟨z, hz1, hz2, hz3⟩
    have hzcp : ∑ i ∈ s, c i * z i = ∑ i ∈ s, p i * z i := by
      have h1 : ∑ i ∈ s, c i * z i = ∑ i ∈ s, (p i * z i + lam * (a i * z i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hp]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hz1, mul_zero, add_zero]
    have hw_eq : w = ∑ i ∈ s, p i * z i := by
      rw [← hz3]
      exact hzcp
    have hCS : (∑ i ∈ s, p i * z i)^2 ≤ P * ∑ i ∈ s, (z i)^2 := by
      simpa [hP] using Finset.sum_mul_sq_le_sq_mul_sq s p z
    calc w^2 = (∑ i ∈ s, p i * z i)^2 := by rw [hw_eq]
      _ ≤ P * ∑ i ∈ s, (z i)^2 := hCS
      _ ≤ P * E := mul_le_mul_of_nonneg_left hz2 hPnonneg
  · -- (<-) Explicit witness z = (w/P) * p.
    intro hwE
    by_cases hP0 : P = 0
    · -- Degenerate case: P = 0 forces w = 0, and z = 0 works.
      have hw0 : w = 0 := by
        have h : w^2 ≤ 0 := by
          rw [hP0] at hwE
          simpa using hwE
        exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg w))
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · simp
      · simpa using hE
      · simp [hw0]
    · have hPpos : 0 < P := lt_of_le_of_ne hPnonneg (Ne.symm hP0)
      refine ⟨fun i => (w / P) * p i, ?_, ?_, ?_⟩
      · have h1 : ∑ i ∈ s, a i * ((w / P) * p i) = (w / P) * ∑ i ∈ s, a i * p i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h1, hsum_ap, mul_zero]
      · have h1 : ∑ i ∈ s, ((w / P) * p i)^2 = (w / P)^2 * P := by
          have h2 : ∑ i ∈ s, ((w / P) * p i)^2 = ∑ i ∈ s, (w / P)^2 * (p i)^2 := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [h2, ← Finset.mul_sum, ← hP]
        rw [h1]
        have h2 : (w / P)^2 * P = w^2 / P := by
          field_simp
        rw [h2]
        rw [div_le_iff₀ hPpos]
        calc w^2 ≤ P * E := hwE
          _ = E * P := by ring
      · have h1 : ∑ i ∈ s, c i * ((w / P) * p i) = (w / P) * ∑ i ∈ s, c i * p i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h1, hsum_cp]
        exact div_mul_cancel₀ w hP0
