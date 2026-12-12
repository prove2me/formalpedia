-- Prove2me | solution 2 for TapeMulV2.product_sum_exact_attainment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:49:03.549606+00:00
-- url     : https://prove2.me/submissions/7379601b-63bc-4e31-999c-22b9cc823146

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_ed.hex_1b.Thm_TapeMulV2_ceilTwoSqrt_spec

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (m : Nat) (hm : 1 ≤ m) :
    let s := ceilTwoSqrt m
    let k := s / 2
    let b := s - s / 2
    1 ≤ k ∧ 1 ≤ b ∧ k + b = s ∧ m ≤ k * b := by
  have hspec := ceilTwoSqrt_spec m hm
  generalize hs_eq : ceilTwoSqrt m = s at hspec ⊢
  have hs2 : 2 ≤ s := by
    match Nat.lt_or_ge s 2 with
    | Or.inr h => exact h
    | Or.inl hlt =>
        have hs1 : s ≤ 1 := by omega
        have hsq : s * s ≤ 1 := by
          calc s * s ≤ 1 * 1 := Nat.mul_le_mul hs1 hs1
            _ = 1 := rfl
        omega
  have hhalf : 4 * ((s / 2) * (s - s / 2)) + (s % 2) = s * s := by
    have hq : s = 2 * (s / 2) + s % 2 := (Nat.div_add_mod s 2).symm
    have hrem : s % 2 = 0 ∨ s % 2 = 1 := by omega
    have h4sq : ∀ t : Nat, (2 * t) * (2 * t) = 4 * (t * t) := fun t => by
      calc (2 * t) * (2 * t)
          = 2 * (t * (2 * t)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (t * t)) := by rw [← Nat.mul_assoc t, Nat.mul_comm t 2, Nat.mul_assoc]
        _ = (2 * 2) * (t * t) := (Nat.mul_assoc _ _ _).symm
        _ = 4 * (t * t) := rfl
    rcases hrem with h0 | h1
    · have hs' : s = 2 * (s / 2) := by omega
      have hsub : s - s / 2 = s / 2 := by omega
      calc 4 * ((s / 2) * (s - s / 2)) + s % 2
          = 4 * ((s / 2) * (s / 2)) := by rw [hsub, h0, Nat.add_zero]
        _ = (2 * (s / 2)) * (2 * (s / 2)) := (h4sq (s / 2)).symm
        _ = s * s := by rw [← hs']
    · have hs' : s = 2 * (s / 2) + 1 := by omega
      have hsub : s - s / 2 = s / 2 + 1 := by omega
      have h1_lhs : 4 * ((s / 2) * (s / 2 + 1)) + 1 = 4 * ((s / 2) * (s / 2)) + 4 * (s / 2) + 1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have h1_rhs : (2 * (s / 2) + 1) * (2 * (s / 2) + 1) =
          4 * ((s / 2) * (s / 2)) + 4 * (s / 2) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, h4sq (s / 2)]
        omega
      calc 4 * ((s / 2) * (s - s / 2)) + s % 2
          = 4 * ((s / 2) * (s / 2 + 1)) + 1 := by rw [hsub, h1]
        _ = 4 * ((s / 2) * (s / 2)) + 4 * (s / 2) + 1 := h1_lhs
        _ = (2 * (s / 2) + 1) * (2 * (s / 2) + 1) := h1_rhs.symm
        _ = s * s := by rw [← hs']
  have hrem_lt : s % 2 < 4 := by omega
  have hprod : m ≤ (s / 2) * (s - s / 2) := by omega
  exact ⟨by omega, by omega, by omega, hprod⟩
