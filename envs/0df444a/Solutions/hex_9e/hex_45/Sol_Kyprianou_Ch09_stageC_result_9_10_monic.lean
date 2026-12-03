-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_monic
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T00:33:31.886427+00:00
-- url     : https://prove2.me/submissions/7a75d45e-d335-4fc0-b665-416b41fc7617

import Mathlib
set_option autoImplicit false

open Polynomial Filter

theorem solution :
    ∀ (n : ℕ) (Q : ℕ → Polynomial ℝ),
      Q 0 = 1 →
      (∀ k : ℕ, k < n →
        (Q (k + 1)).derivative = Polynomial.C (k + 1 : ℝ) * Q k) →
      1 ≤ n →
      (Q n).Monic ∧ (Q n).natDegree = n ∧
        Filter.Tendsto (fun x : ℝ => (Q n).eval x) Filter.atTop Filter.atTop := by
  intro n Q h0 hder hn
  have key : ∀ k, k ≤ n → (Q k).Monic ∧ (Q k).natDegree = k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [h0]
      exact ⟨monic_one, natDegree_one⟩
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      obtain ⟨ihM, ihD⟩ := ih (by omega)
      have hD := hder k hkn
      have hc : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hDdeg : (Q (k + 1)).derivative.natDegree = k := by
        rw [hD, natDegree_C_mul hc, ihD]
      have hQk1 : (Q k).coeff k = 1 := by
        have hlc := ihM.leadingCoeff
        rw [leadingCoeff, ihD] at hlc
        exact hlc
      have h1 : (Q (k + 1)).derivative.coeff k = ((k : ℝ) + 1) := by
        rw [hD, coeff_C_mul, hQk1, mul_one]
      have hcoeff : (Q (k + 1)).coeff (k + 1) = 1 := by
        have h2 := coeff_derivative (Q (k + 1)) k
        rw [h1] at h2
        -- h2 : (k:ℝ) + 1 = (Q (k+1)).coeff (k + 1) * ((k:ℝ) + 1)
        have h3 : (Q (k + 1)).coeff (k + 1) * ((k : ℝ) + 1)
            = 1 * ((k : ℝ) + 1) := by rw [← h2, one_mul]
        exact mul_right_cancel₀ hc h3
      have hge : k + 1 ≤ (Q (k + 1)).natDegree :=
        le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
      have hne0 : Q (k + 1) ≠ 0 := by
        intro hzero
        have : (Q (k + 1)).coeff (k + 1) = 0 := by rw [hzero]; simp
        rw [hcoeff] at this
        exact one_ne_zero this
      have hle : (Q (k + 1)).natDegree ≤ k + 1 := by
        by_contra h
        push_neg at h
        have hm : (Q (k + 1)).coeff (Q (k + 1)).natDegree ≠ 0 := by
          have hlc : (Q (k + 1)).leadingCoeff ≠ 0 :=
            leadingCoeff_ne_zero.mpr hne0
          rwa [leadingCoeff] at hlc
        have hdm : (Q (k + 1)).derivative.coeff ((Q (k + 1)).natDegree - 1) ≠ 0 := by
          rw [coeff_derivative]
          have e1 : (Q (k + 1)).natDegree - 1 + 1 = (Q (k + 1)).natDegree :=
            Nat.sub_add_cancel (by omega)
          rw [e1]
          have e2 : (((Q (k + 1)).natDegree - 1 : ℕ) : ℝ) + 1
              = ((Q (k + 1)).natDegree : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ (Q (k + 1)).natDegree), Nat.cast_one]
            exact sub_add_cancel _ _
          rw [e2]
          exact mul_ne_zero hm (Nat.cast_ne_zero.mpr (by omega : (Q (k + 1)).natDegree ≠ 0))
        have hle2 := le_natDegree_of_ne_zero hdm
        rw [hDdeg] at hle2
        omega
      have hdeg : (Q (k + 1)).natDegree = k + 1 := le_antisymm hle hge
      refine ⟨?_, hdeg⟩
      rw [Monic, leadingCoeff, hdeg]
      exact hcoeff
  obtain ⟨hM, hD⟩ := key n le_rfl
  refine ⟨hM, hD, ?_⟩
  apply (Q n).tendsto_atTop_of_leadingCoeff_nonneg
  · rw [degree_eq_natDegree hM.ne_zero, hD]
    exact_mod_cast (by omega : 0 < n)
  · rw [hM.leadingCoeff]
    exact zero_le_one
